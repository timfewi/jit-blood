import BloodJit.Core

/-!
# Code generation

Register use: `rax` result, `rcx` and `rdx` scratch, `rbx` fuel, `rbp` frame,
`r12` context pointer, `r13` context length, `r14` remaining call depth and
`r15` control block. Every instruction has a fixed length for its constructor,
so `len` gives code sizes without generating code.
-/

namespace BloodJit

/-! ## Fixed positions -/

/-- Words of the control block that the host passes in `rdi`: the host's seven callee-saved
registers, context pointer, context length, fuel, depth, status, result or host function,
and the stack and frame pointer of a waiting program. -/
def blockWords : Nat := 15

def finishPos : Nat := 109
def exitPos : Nat := 172
def trapPos (t : Trap) : Nat := 173 + 29 * (t.code - 1)
def suspendPos : Nat := 376
def resumePos : Nat := 419
def fnBase : Nat := 521

/-- Addresses that stay fixed while one function is compiled. `trapAt` also takes the end of the
branch to the trap, which identifies the place in the program. -/
structure Labels where
  arity : Nat
  fnAt : Nat → Nat
  trapAt : Trap → Nat → Nat
  epilogue : Nat

/-- Displacement for a distance in words. -/
def words (n : Int) : BitVec 32 := BitVec.ofInt 32 (8 * n)

/-- Relative branch from the end of the instruction at `next` to `target`. -/
def rel (target next : Nat) : BitVec 32 := BitVec.ofInt 32 ((target : Int) - (next : Int))

/-- Position of a local relative to `rbp`, in words. -/
def slotOff (arity i : Nat) : Int :=
  if i < arity then 2 + ((arity : Int) - 1 - i) else -((i : Int) - arity + 1)

def Cmp.cond : Cmp → Cond
  | .eq => .e | .ne => .ne | .lt => .b | .le => .be | .gt => .a | .ge => .ae

def Cond.neg : Cond → Cond
  | .b => .ae | .ae => .b | .e => .ne | .ne => .e | .be => .a | .a => .be

/-- Operands that load into `rcx` in one instruction. -/
def atom? (F : Labels) : Tm → Option Instr
  | .lit w => some (.movImm .rcx w)
  | .var i => some (.load .rcx .rbp (words (slotOff F.arity i)))
  | .ctxLen => some (.movRR .rcx .r13)
  | _ => none

def atomLen? : Tm → Option Nat
  | .lit _ => some 10
  | .var _ => some 7
  | .ctxLen => some 3
  | _ => none

def opLen : BinOp → Nat
  | .add | .sub | .mul => 9
  | .div => 15
  | .rem => 18
  | .and | .or | .xor => 3
  | .shl | .shr => 22
  | .cmp _ => 16

def opCode (F : Labels) (op : BinOp) (pos : Nat) : List Instr :=
  let trap (t : Trap) (next : Nat) := rel (F.trapAt t next) next
  let divide := [.test .rcx .rcx, .jcc .e (trap .divZero (pos + 9)), .alu .xor .rdx .rdx, .div .rcx]
  let shift (i : Instr) :=
    [.movImm .rdx 64#64, .alu .cmp .rcx .rdx, .jcc .ae (trap .shift (pos + 19)), i]
  match op with
  | .add => [.alu .add .rax .rcx, .jcc .b (trap .overflow (pos + 9))]
  | .sub => [.alu .sub .rax .rcx, .jcc .b (trap .overflow (pos + 9))]
  | .mul => [.mul .rcx, .jcc .b (trap .overflow (pos + 9))]
  | .div => divide
  | .rem => divide ++ [.movRR .rax .rdx]
  | .and => [.alu .and .rax .rcx]
  | .or => [.alu .or .rax .rcx]
  | .xor => [.alu .xor .rax .rcx]
  | .shl => shift .shl
  | .shr => shift .shr
  | .cmp c => [.alu .cmp .rax .rcx, .movImm .rax 0#64, .setcc c.cond]

/-- Bytes needed after the left operand to leave the operands in `rax` and `rcx`. -/
def rightLen (y : Tm) (lenY : Nat) : Nat := (atomLen? y).getD (2 + lenY + 5)

def rightCode (F : Labels) (y : Tm) (codeY : List Instr) : List Instr :=
  match atom? F y with
  | some i => [i]
  | none => .push .rax :: codeY ++ [.movRR .rcx .rax, .pop .rax]

mutual

def len : Tm → Nat
  | .lit _ => 10
  | .var _ => 7
  | .ctxLen => 3
  | .ctxAt e => len e + 14
  | .bin op x y => len x + (rightLen y (len y) + opLen op)
  | .set _ e => len e + 7
  | .seq x y => len x + len y
  | .ite c x y => lenCnd c + (len x + (5 + len y))
  | .loop c b => 23 + (lenCnd c + (len b + 22))
  | .ret e => len e + 5
  | .brk | .cont => 15
  | .stop _ => 5
  | .call _ args => lenArgs args + 51
  | .host _ args => lenArgs args + 38

def lenArgs : List Tm → Nat
  | [] => 0
  | e :: es => len e + (2 + lenArgs es)

def lenCnd : Cnd → Nat
  | .tm e => len e + 9
  | .cmp _ x y => len x + (rightLen y (len y) + 9)
  | .and a b => lenCnd a + lenCnd b

end

mutual

/-- Code for a term. `t` counts the words between `rbp` and `rsp`; `kb` and `kc` are the
targets of `break` and `continue`. The value ends up in `rax`. -/
def compile (F : Labels) : Tm → (t pos kb kc : Nat) → List Instr
  | .lit w, _, _, _, _ => [.movImm .rax w]
  | .var i, _, _, _, _ => [.load .rax .rbp (words (slotOff F.arity i))]
  | .ctxLen, _, _, _, _ => [.movRR .rax .r13]
  | .ctxAt e, t, pos, kb, kc =>
    compile F e t pos kb kc ++
      [.alu .cmp .rax .r13, .jcc .ae (rel (F.trapAt .bounds (pos + len e + 9)) (pos + len e + 9)), .loadCtx]
  | .bin op x y, t, pos, kb, kc =>
    compile F x t pos kb kc ++
      (rightCode F y (compile F y (t + 1) (pos + len x + 2) kb kc) ++
        opCode F op (pos + len x + rightLen y (len y)))
  | .set i e, t, pos, kb, kc =>
    compile F e t pos kb kc ++ [.store .rbp (words (slotOff F.arity i)) .rax]
  | .seq x y, t, pos, kb, kc => compile F x t pos kb kc ++ compile F y t (pos + len x) kb kc
  | .ite c x y, t, pos, kb, kc =>
    let thenPos := pos + lenCnd c
    let elsePos := thenPos + len x + 5
    compileCnd F c t pos kb kc elsePos ++
      (compile F x t thenPos kb kc ++
        (.jmp (rel (elsePos + len y) elsePos) :: compile F y t elsePos kb kc))
  | .loop c b, t, pos, _, _ =>
    let cndPos := pos + 23
    let bodyPos := cndPos + lenCnd c
    let exit := bodyPos + len b + 5
    [.lea .rsp .rbp (words (-(t : Int))), .test .rbx .rbx,
      .jcc .e (rel (F.trapAt .fuel (pos + 16)) (pos + 16)), .subImm .rbx 1#32] ++
      (compileCnd F c t cndPos exit pos exit ++
        (compile F b t bodyPos exit pos ++
          [.jmp (rel pos exit), .lea .rsp .rbp (words (-(t : Int))), .movImm .rax 0#64]))
  | .ret e, t, pos, kb, kc =>
    compile F e t pos kb kc ++ [.jmp (rel F.epilogue (pos + len e + 5))]
  | .brk, _, pos, kb, _ => [.movImm .rax 0#64, .jmp (rel kb (pos + 15))]
  | .cont, _, pos, _, kc => [.movImm .rax 0#64, .jmp (rel kc (pos + 15))]
  | .stop tr, _, pos, _, _ => [.jmp (rel (F.trapAt tr (pos + 5)) (pos + 5))]
  | .call f args, t, pos, kb, kc =>
    let start := pos + lenArgs args
    compileArgs F args t pos kb kc ++
      [.test .r14 .r14, .jcc .e (rel (F.trapAt .depth (start + 9)) (start + 9)),
        .test .rbx .rbx, .jcc .e (rel (F.trapAt .fuel (start + 18)) (start + 18)),
        .subImm .r14 1#32, .subImm .rbx 1#32,
        .call (rel (F.fnAt f) (start + 37)),
        .addImm .r14 1#32, .lea .rsp .rbp (words (-(t : Int)))]
  | .host f args, t, pos, kb, kc =>
    let start := pos + lenArgs args
    compileArgs F args t pos kb kc ++
      [.test .rbx .rbx, .jcc .e (rel (F.trapAt .fuel (start + 9)) (start + 9)), .subImm .rbx 1#32,
        .movImm .rax f, .call (rel suspendPos (start + 31)), .lea .rsp .rbp (words (-(t : Int)))]

/-- Code that pushes every argument from left to right. -/
def compileArgs (F : Labels) : List Tm → (t pos kb kc : Nat) → List Instr
  | [], _, _, _, _ => []
  | e :: es, t, pos, kb, kc =>
    compile F e t pos kb kc ++ (.push .rax :: compileArgs F es (t + 1) (pos + len e + 2) kb kc)

/-- Code that falls through when the condition holds and jumps to `no` otherwise. -/
def compileCnd (F : Labels) : Cnd → (t pos kb kc no : Nat) → List Instr
  | .tm e, t, pos, kb, kc, no =>
    compile F e t pos kb kc ++ [.test .rax .rax, .jcc .e (rel no (pos + len e + 9))]
  | .cmp c x y, t, pos, kb, kc, no =>
    compile F x t pos kb kc ++
      (rightCode F y (compile F y (t + 1) (pos + len x + 2) kb kc) ++
        [.alu .cmp .rax .rcx, .jcc c.cond.neg (rel no (pos + len x + rightLen y (len y) + 9))])
  | .and a b, t, pos, kb, kc, no =>
    compileCnd F a t pos kb kc no ++ compileCnd F b t (pos + lenCnd a) kb kc no

end

/-! ## Functions and the program image -/

def zeros : Nat → List Instr
  | 0 => []
  | n + 1 => .push .rax :: zeros n

def zerosLoop (n : Nat) : List Instr := List.replicate n (.push .rax)

@[csimp] theorem zeros_loop : @zeros = @zerosLoop := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros, zerosLoop, List.replicate_succ, ih]

def Fn.len (fn : Fn) : Nat := 15 + (2 * (fn.locals - fn.arity) + (BloodJit.len fn.body + 6))

def Fn.labels (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) (fn : Fn) (pos : Nat) : Labels :=
  { arity := fn.arity, fnAt, trapAt
    epilogue := pos + 15 + 2 * (fn.locals - fn.arity) + BloodJit.len fn.body }

def Fn.code (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) (fn : Fn) (pos : Nat) : List Instr :=
  let extra := fn.locals - fn.arity
  let F := fn.labels fnAt trapAt pos
  [.push .rbp, .movRR .rbp .rsp, .movImm .rax 0#64] ++
    (zeros extra ++
      (compile F fn.body extra (pos + 15 + 2 * extra) F.epilogue F.epilogue ++
        [.movRR .rsp .rbp, .pop .rbp, .ret]))

def fnPos (p : Prog) : Nat → Nat
  | 0 => fnBase
  | i + 1 => fnPos p i + ((p[i]?).map Fn.len).getD 0

/-- Saves the callee-saved registers in the control block and loads the machine registers. -/
def saveCode : List Instr :=
  [.store .rdi (words 0) .rsp, .store .rdi (words 1) .rbx, .store .rdi (words 2) .rbp,
    .store .rdi (words 3) .r12, .store .rdi (words 4) .r13, .store .rdi (words 5) .r14,
    .store .rdi (words 6) .r15,
    .load .r12 .rdi (words 7), .load .r13 .rdi (words 8), .load .rbx .rdi (words 9),
    .load .r14 .rdi (words 10), .movRR .r15 .rdi]

/-- The first entry point. Calls the entry function and reports its result. -/
def enterCode (arity mainPos : Nat) : List Instr :=
  saveCode ++
    [.lea .rsp .rdi (words (-(arity : Int))), .call (rel mainPos 92), .store .r15 (words 12) .rax, .movImm .rax 0#64]

/-- Writes status and remaining fuel, restores the host registers and returns. -/
def finishCode : List Instr :=
  [.store .r15 (words 11) .rax, .store .r15 (words 9) .rbx,
    .load .rbx .r15 (words 1), .load .rbp .r15 (words 2), .load .r12 .r15 (words 3),
    .load .r13 .r15 (words 4), .load .r14 .r15 (words 5), .load .rsp .r15 (words 0),
    .load .r15 .r15 (words 6), .ret]

/-- Ends the program with a trap. Leaves the number of its site and the frame pointer for
diagnostics, about which the proof says nothing. -/
def trapCode (t : Trap) : List Instr :=
  [.store .r15 (words 13) .rcx, .store .r15 (words 14) .rbp, .movImm .rax (BitVec.ofNat 64 t.code),
    .jmp (rel finishPos (trapPos t + 29))]

/-- Called for a host call with the function in `rax` and the arguments on the stack. Saves
what the program needs to continue and returns to the host. -/
def suspendCode : List Instr :=
  [.store .r15 (words 12) .rax, .store .r15 (words 13) .rsp, .store .r15 (words 14) .rbp,
    .store .r15 (words 10) .r14, .movImm .rax (BitVec.ofNat 64 askCode),
    .jmp (rel finishPos (suspendPos + 43))]

/-- The second entry point. Takes the answer from the control block and returns to the
instruction after the host call. -/
def resumeCode : List Instr :=
  saveCode ++ [.load .rbp .rdi (words 14), .load .rsp .rdi (words 13), .load .rax .rdi (words 12), .ret]

def allTraps : List Trap := [.overflow, .divZero, .shift, .bounds, .fuel, .depth, .contract]

def fnsCode (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) : Prog → Nat → List Instr
  | [], _ => []
  | fn :: fns, pos => fn.code fnAt trapAt pos ++ fnsCode fnAt trapAt fns (pos + fn.len)

def fnsOnto (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) (code : Array Instr) : Prog → Nat → Array Instr
  | [], _ => code
  | fn :: fns, pos => fnsOnto fnAt trapAt (code ++ fn.code fnAt trapAt pos) fns (pos + fn.len)

def fnsCodeLoop (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) (fns : Prog) (pos : Nat) : List Instr :=
  (fnsOnto fnAt trapAt #[] fns pos).toList

theorem fnsOnto_eq (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) :
    ∀ (fns : Prog) (pos : Nat) (code : Array Instr),
      (fnsOnto fnAt trapAt code fns pos).toList = code.toList ++ fnsCode fnAt trapAt fns pos
  | [], _, code => by simp [fnsOnto, fnsCode]
  | fn :: fns, pos, code => by simp [fnsOnto, fnsCode, fnsOnto_eq fnAt trapAt fns]

@[csimp] theorem fnsCode_loop : @fnsCode = @fnsCodeLoop := by
  funext fnAt trapAt fns pos
  simp [fnsCodeLoop, fnsOnto_eq]

/-! ## Trap sites

Every branch to a trap has its own stub behind the functions. The stub notes the number of the
branch in the image, so the host can tell where in the program the trap occurred. -/

/-- A branch to a trap: the position behind it and the trap. -/
abbrev Site := Nat × Trap

def opSites (op : BinOp) (pos : Nat) (out : Array Site) : Array Site :=
  match op with
  | .add | .sub | .mul => out.push (pos + 9, .overflow)
  | .div | .rem => out.push (pos + 9, .divZero)
  | .shl | .shr => out.push (pos + 19, .shift)
  | .and | .or | .xor | .cmp _ => out

mutual

/-- Adds the sites in the code of a term at `pos` in the order of their positions. Also returns the
end of this code, so that no length is computed a second time. -/
def sites : Tm → Nat → Array Site → Nat × Array Site
  | .lit _, pos, out => (pos + 10, out)
  | .var _, pos, out => (pos + 7, out)
  | .ctxLen, pos, out => (pos + 3, out)
  | .ctxAt e, pos, out =>
    let (stop, out) := sites e pos out
    (stop + 14, out.push (stop + 9, .bounds))
  | .bin op x y, pos, out =>
    let (left, out) := sites x pos out
    let (right, out) := match atomLen? y with
      | some size => (left + size, out)
      | none => let (right, out) := sites y (left + 2) out; (right + 5, out)
    (right + opLen op, opSites op right out)
  | .set _ e, pos, out => let (stop, out) := sites e pos out; (stop + 7, out)
  | .seq x y, pos, out => let (stop, out) := sites x pos out; sites y stop out
  | .ite c x y, pos, out =>
    let (stop, out) := sitesCnd c pos out
    let (stop, out) := sites x stop out
    sites y (stop + 5) out
  | .loop c b, pos, out =>
    let (stop, out) := sitesCnd c (pos + 23) (out.push (pos + 16, .fuel))
    let (stop, out) := sites b stop out
    (stop + 22, out)
  | .ret e, pos, out => let (stop, out) := sites e pos out; (stop + 5, out)
  | .brk, pos, out | .cont, pos, out => (pos + 15, out)
  | .stop t, pos, out => (pos + 5, out.push (pos + 5, t))
  | .call _ args, pos, out =>
    let (stop, out) := sitesArgs args pos out
    (stop + 51, (out.push (stop + 9, .depth)).push (stop + 18, .fuel))
  | .host _ args, pos, out =>
    let (stop, out) := sitesArgs args pos out
    (stop + 38, out.push (stop + 9, .fuel))

def sitesArgs : List Tm → Nat → Array Site → Nat × Array Site
  | [], pos, out => (pos, out)
  | e :: es, pos, out => let (stop, out) := sites e pos out; sitesArgs es (stop + 2) out

def sitesCnd : Cnd → Nat → Array Site → Nat × Array Site
  | .tm e, pos, out => let (stop, out) := sites e pos out; (stop + 9, out)
  | .cmp _ x y, pos, out =>
    let (left, out) := sites x pos out
    match atomLen? y with
    | some size => (left + size + 9, out)
    | none => let (right, out) := sites y (left + 2) out; (right + 14, out)
  | .and a b, pos, out => let (stop, out) := sitesCnd a pos out; sitesCnd b stop out

end

def opCount : BinOp → Nat
  | .and | .or | .xor | .cmp _ => 0
  | _ => 1

mutual

/-- Number of sites in the code of a term. -/
def siteCount : Tm → Nat
  | .lit _ | .var _ | .ctxLen | .brk | .cont => 0
  | .stop _ => 1
  | .ctxAt e => siteCount e + 1
  | .bin op x y => siteCount x + siteCount y + opCount op
  | .set _ e | .ret e => siteCount e
  | .seq x y => siteCount x + siteCount y
  | .ite c x y => siteCountCnd c + siteCount x + siteCount y
  | .loop c b => siteCountCnd c + siteCount b + 1
  | .call _ args => siteCountArgs args + 2
  | .host _ args => siteCountArgs args + 1

def siteCountArgs : List Tm → Nat
  | [] => 0
  | e :: es => siteCount e + siteCountArgs es

def siteCountCnd : Cnd → Nat
  | .tm e => siteCount e
  | .cmp _ x y => siteCount x + siteCount y
  | .and a b => siteCountCnd a + siteCountCnd b

end

theorem opSites_size (op : BinOp) (pos : Nat) (out : Array Site) :
    (opSites op pos out).size = out.size + opCount op := by
  cases op <;> simp [opSites, opCount]

theorem siteCount_atom {y : Tm} {size : Nat} (h : atomLen? y = some size) : siteCount y = 0 := by
  cases y <;> simp_all [atomLen?, siteCount]

mutual

/-- The search for sites ends where the code ends and finds as many as `siteCount`. -/
theorem sites_spec : ∀ (e : Tm) (pos : Nat) (out : Array Site),
    (sites e pos out).1 = pos + len e ∧ (sites e pos out).2.size = out.size + siteCount e
  | .lit _, _, _ | .var _, _, _ | .ctxLen, _, _ | .brk, _, _ | .cont, _, _ | .stop _, _, _ => by
    simp [sites, len, siteCount]
  | .ctxAt e, pos, out | .set _ e, pos, out | .ret e, pos, out => by
    have := sites_spec e pos out
    simp only [sites, len, siteCount, Array.size_push]; omega
  | .bin op x y, pos, out => by
    have h₁ := sites_spec x pos out
    have h₂ := sites_spec y ((sites x pos out).1 + 2) (sites x pos out).2
    cases h : atomLen? y with
    | some size =>
      have := siteCount_atom h
      simp only [sites, len, siteCount, h, rightLen, Option.getD_some, opSites_size]; omega
    | none => simp only [sites, len, siteCount, h, rightLen, Option.getD_none, opSites_size]; omega
  | .seq x y, pos, out => by
    have h₁ := sites_spec x pos out
    have h₂ := sites_spec y (sites x pos out).1 (sites x pos out).2
    simp only [sites, len, siteCount]; omega
  | .ite c x y, pos, out => by
    have h₁ := sitesCnd_spec c pos out
    have h₂ := sites_spec x (sitesCnd c pos out).1 (sitesCnd c pos out).2
    have h₃ := sites_spec y ((sites x (sitesCnd c pos out).1 (sitesCnd c pos out).2).1 + 5)
      (sites x (sitesCnd c pos out).1 (sitesCnd c pos out).2).2
    simp only [sites, len, siteCount]; omega
  | .loop c b, pos, out => by
    have h₁ := sitesCnd_spec c (pos + 23) (out.push (pos + 16, .fuel))
    have h₂ := sites_spec b (sitesCnd c (pos + 23) (out.push (pos + 16, .fuel))).1
      (sitesCnd c (pos + 23) (out.push (pos + 16, .fuel))).2
    simp only [Array.size_push] at h₁
    simp only [sites, len, siteCount]; omega
  | .call _ args, pos, out | .host _ args, pos, out => by
    have := sitesArgs_spec args pos out
    simp only [sites, len, siteCount, Array.size_push]; omega

theorem sitesArgs_spec : ∀ (args : List Tm) (pos : Nat) (out : Array Site),
    (sitesArgs args pos out).1 = pos + lenArgs args ∧
      (sitesArgs args pos out).2.size = out.size + siteCountArgs args
  | [], _, _ => by simp [sitesArgs, lenArgs, siteCountArgs]
  | e :: es, pos, out => by
    have h₁ := sites_spec e pos out
    have h₂ := sitesArgs_spec es ((sites e pos out).1 + 2) (sites e pos out).2
    simp only [sitesArgs, lenArgs, siteCountArgs]; omega

theorem sitesCnd_spec : ∀ (c : Cnd) (pos : Nat) (out : Array Site),
    (sitesCnd c pos out).1 = pos + lenCnd c ∧
      (sitesCnd c pos out).2.size = out.size + siteCountCnd c
  | .tm e, pos, out => by
    have := sites_spec e pos out
    simp only [sitesCnd, lenCnd, siteCountCnd]; omega
  | .cmp _ x y, pos, out => by
    have h₁ := sites_spec x pos out
    have h₂ := sites_spec y ((sites x pos out).1 + 2) (sites x pos out).2
    cases h : atomLen? y with
    | some size =>
      have := siteCount_atom h
      simp only [sitesCnd, lenCnd, siteCountCnd, h, rightLen, Option.getD_some]; omega
    | none => simp only [sitesCnd, lenCnd, siteCountCnd, h, rightLen, Option.getD_none]; omega
  | .and a b, pos, out => by
    have h₁ := sitesCnd_spec a pos out
    have h₂ := sitesCnd_spec b (sitesCnd a pos out).1 (sitesCnd a pos out).2
    simp only [sitesCnd, lenCnd, siteCountCnd]; omega

end

def fnsSites : Prog → Nat → Array Site → Array Site
  | [], _, out => out
  | fn :: fns, pos, out =>
    let (stop, out) := sites fn.body (pos + 15 + 2 * (fn.locals - fn.arity)) out
    fnsSites fns (stop + 6) out

theorem fnsSites_size : ∀ (p : Prog) (pos : Nat) (out : Array Site),
    (fnsSites p pos out).size = out.size + (p.map (siteCount ·.body)).sum
  | [], _, _ => by simp [fnsSites]
  | fn :: fns, pos, out => by
    have h₁ := (sites_spec fn.body (pos + 15 + 2 * (fn.locals - fn.arity)) out).2
    simp only [fnsSites, fnsSites_size fns, List.map_cons, List.sum_cons]; omega

/-- All sites of an image and the position of the first stub. -/
structure Sites where
  base : Nat
  all : Array Site

def Prog.sites (fnAt : Nat → Nat) (p : Prog) : Sites :=
  { base := fnAt p.length, all := fnsSites p fnBase #[] }

/-- Number of the first site from `low` on that does not lie in front of `pos`, if the search has
enough steps. -/
def Sites.search (s : Sites) (pos : Nat) : (steps low high : Nat) → Nat
  | 0, low, _ => low
  | steps + 1, low, high =>
    if high ≤ low then low else
      let middle := (low + high) / 2
      if (s.all[middle]?.map (·.1)).getD pos < pos then s.search pos steps (middle + 1) high
      else s.search pos steps low middle

/-- The target of a branch to the trap `t` that ends at `pos`. A branch without a site of its own
would go straight to the trap. The proof does not depend on the search. -/
def Sites.trapAt (s : Sites) (t : Trap) (pos : Nat) : Nat :=
  let i := s.search pos 64 0 s.all.size
  match s.all[i]? with
  | some (stop, other) => if stop = pos ∧ other = t then s.base + 15 * i else trapPos t
  | none => trapPos t

def stubCode (base i : Nat) (t : Trap) : List Instr :=
  [.movImm .rcx (BitVec.ofNat 64 i), .jmp (rel (trapPos t) (base + 15 * i + 15))]

def stubsCode (base : Nat) : List Site → Nat → List Instr
  | [], _ => []
  | (_, t) :: rest, i => stubCode base i t ++ stubsCode base rest (i + 1)

def stubsOnto (base : Nat) (code : Array Instr) : List Site → Nat → Array Instr
  | [], _ => code
  | (_, t) :: rest, i => stubsOnto base (code ++ stubCode base i t) rest (i + 1)

def stubsCodeLoop (base : Nat) (all : List Site) (i : Nat) : List Instr := (stubsOnto base #[] all i).toList

theorem stubsOnto_eq (base : Nat) : ∀ (all : List Site) (i : Nat) (code : Array Instr),
    (stubsOnto base code all i).toList = code.toList ++ stubsCode base all i
  | [], _, code => by simp [stubsOnto, stubsCode]
  | (_, t) :: rest, i, code => by simp [stubsOnto, stubsCode, stubsOnto_eq base rest]

@[csimp] theorem stubsCode_loop : @stubsCode = @stubsCodeLoop := by
  funext base all i
  simp [stubsCodeLoop, stubsOnto_eq]

def programCode (fnAt : Nat → Nat) (s : Sites) (p : Prog) (main arity : Nat) : List Instr :=
  enterCode arity (fnAt main) ++
    (finishCode ++ (allTraps.flatMap trapCode ++
      (suspendCode ++ (resumeCode ++ (fnsCode fnAt s.trapAt p fnBase ++ stubsCode s.base s.all.toList 0)))))

/-- Limits that keep every displacement and branch inside 32 bits. -/
def Prog.fits (s : Sites) (p : Prog) : Bool :=
  p.all (fun fn => fn.arity ≤ fn.locals && fn.arity < 2 ^ 20 && fn.frame < 2 ^ 20) &&
    s.base + 15 * s.all.size < 2 ^ 31

def assembleAt (fnAt : Nat → Nat) (p : Prog) (main : Nat) : Option (List Byte) :=
  let s := p.sites fnAt
  match p[main]? with
  | some fn => if p.fits s then some (encodeAll (programCode fnAt s p main fn.arity)) else none
  | none => none

/-- Where the compiled program branches for a trap, see `Sites.trapAt`. -/
def sitePos (p : Prog) : Trap → Nat → Nat := (p.sites (fnPos p)).trapAt

/-- The verified compiler: raw machine code for a program with entry function `main`. -/
def assemble (p : Prog) : Nat → Option (List Byte) := assembleAt (fnPos p) p

end BloodJit
