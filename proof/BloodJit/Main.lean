import BloodJit.Calls
import BloodJit.Total

/-!
# The main theorem

`jit_correct` speaks about the raw bytes returned by `assemble`. Started through
the C calling convention, they always reach the final `ret`. At that point the
control block holds the unique outcome of the interpreter, every callee-saved
register has its original value and no access has left the stack region or the
context.
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat}

theorem size_traps : sizeAll (allTraps.flatMap trapCode) = 90 := rfl

theorem size_enter (arity mainPos : Nat) : sizeAll (enterCode arity mainPos) = 109 := by
  simp only [enterCode, sizeAll, size]

theorem size_fnCode (fnAt : Nat → Nat) (trapAt : Trap → Nat) (fn : Fn) (pos : Nat) :
    sizeAll (fn.code fnAt trapAt pos) = fn.len := by
  simp only [Fn.code, sizeAll_append, size_zeros, size_compile, sizeAll, size, Fn.len]

/-- The image of a suffix of the function table contains each function at its position. -/
theorem fns_at : ∀ (rest done : Prog), p = done ++ rest →
    At E (fnPos p done.length) (fnsCode (fnPos p) rest (fnPos p done.length)) →
    ∀ (i : Nat) (fn : Fn), rest[i]? = some fn →
      At E (fnPos p (done.length + i)) (fn.code (fnPos p) trapPos (fnPos p (done.length + i))) := by
  intro rest
  induction rest with
  | nil => intro done _ _ i fn h; simp at h
  | cons g rest ih =>
    intro done hp at_ i fn h
    simp only [fnsCode] at at_
    have hnext : fnPos p (done.length + 1) = fnPos p done.length + g.len := by
      have : p[done.length]? = some g := by rw [hp]; simp
      simp [fnPos, this]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact at_.left
    | succ i =>
      have at' := at_.right
      rw [size_fnCode, ← hnext] at at'
      have := ih (done ++ [g]) (by simp [hp]) (by simpa using at') i fn (by simpa using h)
      have e : done.length + (i + 1) = (done ++ [g]).length + i := by simp; omega
      rw [e]; exact this

theorem frame_le {fn : Fn} : ∀ {p : Prog}, fn ∈ p → fn.frame ≤ p.frame := by
  intro p
  induction p with
  | nil => intro h; cases h
  | cons g p ih =>
    intro h
    simp only [Prog.frame, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem size_fnsCode : ∀ (rest done : Prog), p = done ++ rest →
    fnPos p done.length + sizeAll (fnsCode (fnPos p) rest (fnPos p done.length)) = fnPos p p.length := by
  intro rest
  induction rest with
  | nil => intro done hp; simp only [fnsCode, sizeAll, hp, List.append_nil, Nat.add_zero]
  | cons g rest ih =>
    intro done hp
    have hnext : fnPos p (done.length + 1) = fnPos p done.length + g.len := by
      have : p[done.length]? = some g := by rw [hp]; simp
      simp [fnPos, this]
    have := ih (done ++ [g]) (by simp [hp])
    simp only [List.length_append, List.length_singleton, hnext] at this
    simp only [fnsCode, sizeAll_append, size_fnCode]
    omega

/-- The four sections of the program image. -/
theorem sections {arity main : Nat} (h : At E 0 (programCode (fnPos p) p main arity)) :
    At E 0 (enterCode arity (fnPos p main)) ∧ At E 109 finishCode ∧
      At E 173 (allTraps.flatMap trapCode) ∧ At E 263 (fnsCode (fnPos p) p 263) := by
  have e₂ : sizeAll finishCode = 64 := rfl
  have h₁ := h.right
  rw [size_enter] at h₁
  have h₂ := h₁.right
  rw [e₂] at h₂
  have h₃ := h₂.right
  rw [size_traps] at h₃
  exact ⟨h.left, h₁.left, h₂.left, h₃⟩

/-- User addresses end here. Below this bound every address is canonical with 48-bit and with
57-bit virtual addresses, so the processor accepts it. -/
def addressLimit : Nat := 2 ^ 47

/-- Two byte ranges without a common address. -/
def Apart (a aLength b bLength : Nat) : Prop := a + aLength ≤ b ∨ b + bLength ≤ a

/-- What the host sets up before calling the code. The host writes the context pointer, its
length, fuel and depth to the control block and the arguments below it. The model has no page
permissions. They are the host's duty as well: the stack is writable, the context and the
host's own stack are readable, the code is executable, and nothing else writes to them
during the call. -/
structure HostCall (E : Env) (p : Prog) (K main : Nat) (fn : Fn) (args : List Word)
    (fuel depth : Word) (m : Mach) : Prop where
  code : assemble p main = some E.code
  entry : p[main]? = some fn
  arity : args.length = fn.arity
  stack : E.stackBase + 8 * E.slots ≤ addressLimit
  aligned : 8 ∣ E.stackBase
  block : K + blockWords ≤ E.slots
  room : fn.arity + p.frame * (depth.toNat + 1) ≤ K
  ctxFit : E.ctxBase.toNat + E.ctx.length ≤ addressLimit
  codeFit : E.codeBase.toNat + E.code.length ≤ addressLimit
  ctxApart : Apart E.stackBase (8 * E.slots) E.ctxBase.toNat E.ctx.length
  codeApart : Apart E.stackBase (8 * E.slots) E.codeBase.toNat E.code.length
  ctxCodeApart : Apart E.ctxBase.toNat E.ctx.length E.codeBase.toNat E.code.length
  /-- The slot with the host's return address lies outside the region the code writes to. -/
  returnFit : (m.regs .rsp).toNat + 8 ≤ addressLimit
  returnApart : Apart E.stackBase (8 * E.slots) (m.regs .rsp).toNat 8
  pc : m.pc = 0
  rdi : m.regs .rdi = E.addr K
  ctxPtr : m.mem (K + 7) = E.ctxBase
  ctxLen : m.mem (K + 8) = BitVec.ofNat 64 E.ctx.length
  fuel : m.mem (K + 9) = fuel
  depth : m.mem (K + 10) = depth
  args : ∀ i w, args[i]? = some w → m.mem (K - 1 - i) = w

/-- The control block reports an outcome. -/
def Reports (K : Nat) (m : Mach) : Outcome → Prop
  | .value w left => m.mem (K + 11) = 0#64 ∧ m.mem (K + 12) = w ∧ m.mem (K + 9) = left
  | .trap t left => m.mem (K + 11) = BitVec.ofNat 64 t.code ∧ m.mem (K + 9) = left

def calleeSaved : List Reg := [.rbx, .rbp, .rsp, .r12, .r13, .r14, .r15]

/-- The machine stands at the `ret` that leaves the generated code, with the host's registers
restored. By `HostCall.returnApart` the slot at the restored `rsp` is out of reach for the
code, so this `ret` pops the return address that the host's call pushed. -/
structure Returned (E : Env) (K : Nat) (out : Outcome) (m m' : Mach) : Prop where
  pc : m'.pc = exitPos
  atRet : decode (E.code.drop exitPos) = some (.ret, 1)
  saved : ∀ r, r ∈ calleeSaved → m'.regs r = m.regs r
  reports : Reports K m' out
  above : ∀ k, K + blockWords ≤ k → m'.mem k = m.mem k

theorem global_of_call {main : Nat} {fn : Fn} {args : List Word} {fuel depth : Word} {m : Mach}
    (h : HostCall E p K main fn args fuel depth m) :
    Global E p K ∧ At E 0 (programCode (fnPos p) p main fn.arity) := by
  have hc := h.code
  simp only [assemble, assembleAt, h.entry] at hc
  split at hc
  · rename_i hfit
    have hcode := Option.some.inj hc
    simp only [Prog.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfit
    have at_ : At E 0 (programCode (fnPos p) p main fn.arity) := ⟨[], by simp [hcode]⟩
    have atFns : At E (fnPos p 0) (fnsCode (fnPos p) p (fnPos p 0)) := by
      exact (sections at_).2.2.2
    have stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64 := Nat.le_trans h.stack (by decide)
    have ctxFit : E.ctxBase.toNat + E.ctx.length < 2 ^ 64 := Nat.lt_of_le_of_lt h.ctxFit (by decide)
    refine ⟨{ small := ?_, fnAt := ?_, fnFit := ?_, stack := stack, block := h.block, ctxFit := ctxFit }, at_⟩
    · have hsize := size_fnsCode (p := p) p [] rfl
      simp only [List.length_nil] at hsize
      have : E.code.length = fnPos p 0 + sizeAll (fnsCode (fnPos p) p (fnPos p 0)) := by
        rw [← hcode, encodeAll_length]
        simp only [programCode, sizeAll_append, size_traps]
        have e2 : sizeAll finishCode = 64 := rfl
        have e3 : fnPos p 0 = 263 := rfl
        have e4 : fnBase = 263 := rfl
        rw [size_enter, e2, e3, e4]; omega
      omega
    · intro f g hg
      have := fns_at (E := E) p [] rfl atFns f g hg
      simpa using this
    · intro f g hg
      have hmem := List.mem_of_getElem? hg
      have := hfit.1 g hmem
      exact ⟨this.1.1, this.1.2, this.2, frame_le hmem⟩
  · cases hc

/-- Writes the status, restores the host and stops at `ret`. -/
theorem run_finish {m₀ m : Mach} {left : Word} {arity main : Nat} (G : Global E p K)
    (at_ : At E 0 (programCode (fnPos p) p main arity)) (hpc : m.pc = finishPos)
    (r15 : m.regs .r15 = E.addr K) (rbx : m.regs .rbx = left)
    (saved : ∀ i, (h : i < 7) → m.mem (K + i) =
      m₀.regs ([Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15][i]'h)) :
    ∃ m', Reach E m m' ∧ (m'.pc = exitPos ∧ decode (E.code.drop exitPos) = some (.ret, 1)) ∧
      (∀ r, r ∈ calleeSaved → m'.regs r = m₀.regs r) ∧ m'.mem (K + 11) = m.regs .rax ∧
      m'.mem (K + 9) = left ∧ ∀ k, k ≠ K + 11 → k ≠ K + 9 → m'.mem k = m.mem k := by
  have hB := G.block
  simp only [blockWords] at hB
  have cell : ∀ i : Nat, i < 13 → E.addr K + (words (i : Int)).signExtend 64 = E.addr (K + i) :=
    fun i hi => addr_offset (by omega) (by omega) (by omega)
  have slot : ∀ i : Nat, i < 13 → E.slot? (E.addr (K + i)) = some (K + i) :=
    fun i hi => slot_addr G.stack (by omega)
  have a₀ := (sections at_).2.1
  have a₁ : At E 116 _ := a₀.tail
  have a₂ : At E 123 _ := a₁.tail
  have a₃ : At E 130 _ := a₂.tail
  have a₄ : At E 137 _ := a₃.tail
  have a₅ : At E 144 _ := a₄.tail
  have a₆ : At E 151 _ := a₅.tail
  have a₇ : At E 158 _ := a₆.tail
  have a₈ : At E 165 _ := a₇.tail
  have a₉ : At E 172 _ := a₈.tail
  have c₁₁ : E.addr K + (words 11).signExtend 64 = E.addr (K + 11) := cell 11 (by decide)
  have c₉ : E.addr K + (words 9).signExtend 64 = E.addr (K + 9) := cell 9 (by decide)
  let q₁ := (m.write (K + 11) (m.regs .rax)).goto 116
  have s₁ : Reach E m q₁ := .one a₀ hpc (by
    simp only [exec, Base.reg, r15, c₁₁, slot 11 (by decide), Option.map_some, size]; rfl)
  let q₂ := (q₁.write (K + 9) left).goto 123
  have s₂ : Reach E q₁ q₂ := .one a₁ rfl (by
    have e : q₁.regs .r15 = E.addr K := r15
    have e' : q₁.regs .rbx = left := rbx
    simp only [exec, Base.reg, e, e', c₉, slot 9 (by decide), Option.map_some, size]; rfl)
  have mem₂ : ∀ k, k ≠ K + 11 → k ≠ K + 9 → q₂.mem k = m.mem k := by
    intro k h1 h2; simp [q₂, q₁, Mach.write, Mach.goto, h1, h2]
  have load : ∀ (q : Mach) (pos i : Nat) (r : Reg) (is : List Instr), i < 13 → q.pc = pos →
      q.regs .r15 = E.addr K → At E pos (.load r .r15 (words (i : Int)) :: is) →
      Reach E q ((q.set r (q.mem (K + i))).goto (pos + 7)) := by
    intro q pos i r is hi hp hr hat
    exact .one hat hp (by simp only [exec, Base.reg, hr, cell i hi, slot i hi, Option.map_some, size])
  let q₃ := (q₂.set .rbx (q₂.mem (K + 1))).goto 130
  let q₄ := (q₃.set .rbp (q₂.mem (K + 2))).goto 137
  let q₅ := (q₄.set .r12 (q₂.mem (K + 3))).goto 144
  let q₆ := (q₅.set .r13 (q₂.mem (K + 4))).goto 151
  let q₇ := (q₆.set .r14 (q₂.mem (K + 5))).goto 158
  let q₈ := (q₇.set .rsp (q₂.mem (K + 0))).goto 165
  let q₉ := (q₈.set .r15 (q₂.mem (K + 6))).goto 172
  have s₃ : Reach E q₂ q₃ := load q₂ 123 1 .rbx _ (by decide) rfl r15 a₂
  have s₄ : Reach E q₃ q₄ := load q₃ 130 2 .rbp _ (by decide) rfl r15 a₃
  have s₅ : Reach E q₄ q₅ := load q₄ 137 3 .r12 _ (by decide) rfl r15 a₄
  have s₆ : Reach E q₅ q₆ := load q₅ 144 4 .r13 _ (by decide) rfl r15 a₅
  have s₇ : Reach E q₆ q₇ := load q₆ 151 5 .r14 _ (by decide) rfl r15 a₆
  have s₈ : Reach E q₇ q₈ := load q₇ 158 0 .rsp _ (by decide) rfl r15 a₇
  have s₉ : Reach E q₈ q₉ := load q₈ 165 6 .r15 _ (by decide) rfl r15 a₈
  refine ⟨q₉, s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans (s₈.trans s₉))))))),
    ?_, ?_, ?_, ?_, mem₂⟩
  · refine ⟨rfl, ?_⟩
    obtain ⟨rest, hrest⟩ := a₉
    show decode (E.code.drop 172) = _
    rw [hrest]; exact decode_encode .ret _
  · intro r hr
    have val : ∀ i, (h : i < 7) → q₂.mem (K + i) = m₀.regs ([Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15][i]'h) :=
      fun i hi => by rw [mem₂ _ (by omega) (by omega), saved i hi]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact val 1 (by decide)
    · exact val 2 (by decide)
    · exact val 0 (by decide)
    · exact val 3 (by decide)
    · exact val 4 (by decide)
    · exact val 5 (by decide)
    · exact val 6 (by decide)
  · show q₂.mem (K + 11) = _
    simp [q₂, q₁, Mach.write, Mach.goto]
  · show q₂.mem (K + 9) = _
    simp [q₂, Mach.write, Mach.goto]

theorem trap_at {arity main : Nat} (at_ : At E 0 (programCode (fnPos p) p main arity)) (t : Trap) :
    ∃ is, At E (trapPos t) (.movImm .rax (BitVec.ofNat 64 t.code) ::
      .jmp (rel finishPos (trapPos t + 15)) :: is) := by
  have a₀ : At E 173 [_, _, _, _, _, _, _, _, _, _, _, _] := (sections at_).2.2.1
  have a₁ : At E 188 _ := a₀.tail.tail
  have a₂ : At E 203 _ := a₁.tail.tail
  have a₃ : At E 218 _ := a₂.tail.tail
  have a₄ : At E 233 _ := a₃.tail.tail
  have a₅ : At E 248 _ := a₄.tail.tail
  cases t
  · exact ⟨_, a₀⟩
  · exact ⟨_, a₁⟩
  · exact ⟨_, a₂⟩
  · exact ⟨_, a₃⟩
  · exact ⟨_, a₄⟩
  · exact ⟨_, a₅⟩

/-- Forward simulation from the host call to the final `ret`. -/
theorem compiler_correct {main : Nat} {fn : Fn} {args : List Word} {fuel depth : Word} {m : Mach}
    {n : Nat} {out : Outcome} (h : HostCall E p K main fn args fuel depth m)
    (he : runFn p E.ctx main args fuel depth n = some out) :
    ∃ m', Reach E m m' ∧ Returned E K out m m' := by
  obtain ⟨G, at_⟩ := global_of_call h
  have hB := G.block
  simp only [blockWords] at hB
  have hroom := h.room
  rw [Nat.mul_add, Nat.mul_one] at hroom
  obtain ⟨hAL, hA20, hF20, hFle⟩ := G.fnFit main fn h.entry
  have hfr2 : 2 ≤ fn.frame := by simp only [Fn.frame]; omega
  have hsmall := G.small
  have cell : ∀ i : Nat, i < 13 → E.addr K + (words (i : Int)).signExtend 64 = E.addr (K + i) :=
    fun i hi => addr_offset (by omega) (by omega) (by omega)
  have slot : ∀ i : Nat, i < 13 → E.slot? (E.addr (K + i)) = some (K + i) :=
    fun i hi => slot_addr G.stack (by omega)
  have a₀ := (sections at_).1
  have a₁ : At E 7 _ := a₀.tail
  have a₂ : At E 14 _ := a₁.tail
  have a₃ : At E 21 _ := a₂.tail
  have a₄ : At E 28 _ := a₃.tail
  have a₅ : At E 35 _ := a₄.tail
  have a₆ : At E 42 _ := a₅.tail
  have a₇ : At E 49 _ := a₆.tail
  have a₈ : At E 56 _ := a₇.tail
  have a₉ : At E 63 _ := a₈.tail
  have a₁₀ : At E 70 _ := a₉.tail
  have a₁₁ : At E 77 _ := a₁₀.tail
  have a₁₂ : At E 80 _ := a₁₁.tail
  have a₁₃ : At E 87 _ := a₁₂.tail
  have a₁₄ : At E 92 _ := a₁₃.tail
  have a₁₅ : At E 99 _ := a₁₄.tail
  have store : ∀ (q : Mach) (pos i : Nat) (r : Reg) (is : List Instr), i < 13 → q.pc = pos →
      q.regs .rdi = E.addr K → At E pos (.store .rdi (words (i : Int)) r :: is) →
      Reach E q ((q.write (K + i) (q.regs r)).goto (pos + 7)) := by
    intro q pos i r is hi hp hr hat
    exact .one hat hp (by simp only [exec, Base.reg, hr, cell i hi, slot i hi, Option.map_some, size])
  have load : ∀ (q : Mach) (pos i : Nat) (r : Reg) (is : List Instr), i < 13 → q.pc = pos →
      q.regs .rdi = E.addr K → At E pos (.load r .rdi (words (i : Int)) :: is) →
      Reach E q ((q.set r (q.mem (K + i))).goto (pos + 7)) := by
    intro q pos i r is hi hp hr hat
    exact .one hat hp (by simp only [exec, Base.reg, hr, cell i hi, slot i hi, Option.map_some, size])
  let q₁ := (m.write (K + 0) (m.regs .rsp)).goto 7
  let q₂ := (q₁.write (K + 1) (m.regs .rbx)).goto 14
  let q₃ := (q₂.write (K + 2) (m.regs .rbp)).goto 21
  let q₄ := (q₃.write (K + 3) (m.regs .r12)).goto 28
  let q₅ := (q₄.write (K + 4) (m.regs .r13)).goto 35
  let q₆ := (q₅.write (K + 5) (m.regs .r14)).goto 42
  let q₇ := (q₆.write (K + 6) (m.regs .r15)).goto 49
  have s₁ : Reach E m q₁ := store m 0 0 .rsp _ (by decide) h.pc h.rdi a₀
  have s₂ : Reach E q₁ q₂ := store q₁ 7 1 .rbx _ (by decide) rfl h.rdi a₁
  have s₃ : Reach E q₂ q₃ := store q₂ 14 2 .rbp _ (by decide) rfl h.rdi a₂
  have s₄ : Reach E q₃ q₄ := store q₃ 21 3 .r12 _ (by decide) rfl h.rdi a₃
  have s₅ : Reach E q₄ q₅ := store q₄ 28 4 .r13 _ (by decide) rfl h.rdi a₄
  have s₆ : Reach E q₅ q₆ := store q₅ 35 5 .r14 _ (by decide) rfl h.rdi a₅
  have s₇ : Reach E q₆ q₇ := store q₆ 42 6 .r15 _ (by decide) rfl h.rdi a₆
  have saved₇ : ∀ i, (hi : i < 7) → q₇.mem (K + i) =
      m.regs ([Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15][i]'hi) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q₇, q₆, q₅, q₄, q₃, q₂, q₁, Mach.write, Mach.goto]
  have mem₇ : ∀ k, (k < K ∨ K + 7 ≤ k) → q₇.mem k = m.mem k := by
    intro k hk
    have : ∀ i, i < 7 → k ≠ K + i := fun i hi => by omega
    simp [q₇, q₆, q₅, q₄, q₃, q₂, q₁, Mach.write, Mach.goto, this 1 (by decide),
      this 2 (by decide), this 3 (by decide), this 4 (by decide), this 5 (by decide), this 6 (by decide),
      show k ≠ K by omega]
  let q₈ := (q₇.set .r12 (q₇.mem (K + 7))).goto 56
  let q₉ := (q₈.set .r13 (q₇.mem (K + 8))).goto 63
  let q₁₀ := (q₉.set .rbx (q₇.mem (K + 9))).goto 70
  let q₁₁ := (q₁₀.set .r14 (q₇.mem (K + 10))).goto 77
  have s₈ : Reach E q₇ q₈ := load q₇ 49 7 .r12 _ (by decide) rfl h.rdi a₇
  have s₉ : Reach E q₈ q₉ := load q₈ 56 8 .r13 _ (by decide) rfl h.rdi a₈
  have s₁₀ : Reach E q₉ q₁₀ := load q₉ 63 9 .rbx _ (by decide) rfl h.rdi a₉
  have s₁₁ : Reach E q₁₀ q₁₁ := load q₁₀ 70 10 .r14 _ (by decide) rfl h.rdi a₁₀
  let q₁₂ := (q₁₁.set .r15 (E.addr K)).goto 80
  have s₁₂ : Reach E q₁₁ q₁₂ := .one a₁₁ rfl (by
    have e : q₁₁.regs .rdi = E.addr K := h.rdi
    simp only [exec, e, size]; rfl)
  let q₁₃ := (q₁₂.set .rsp (E.addr (K - fn.arity))).goto 87
  have s₁₃ : Reach E q₁₂ q₁₃ := .one a₁₂ rfl (by
    have e : q₁₂.regs .rdi = E.addr K := h.rdi
    have e' : E.addr K + (words (-(fn.arity : Int))).signExtend 64 = E.addr (K - fn.arity) :=
      addr_offset (by omega) (by omega) (by omega)
    simp only [exec, Base.reg, e, e', size]; rfl)
  let k := K - fn.arity - 1
  have hfb : fnPos p main < 2 ^ 31 := by
    have := (G.fnAt main fn h.entry).next (i := .push .rbp); omega
  let q₁₄ := ((q₁₃.write k (E.codeBase + BitVec.ofNat 64 92)).set .rsp (E.addr k)).goto (fnPos p main)
  have s₁₄ : Reach E q₁₃ q₁₄ := .one a₁₃ rfl (by
    have e : q₁₃.regs .rsp - 8#64 = E.addr k := by
      show E.addr (K - fn.arity) - 8#64 = _
      rw [addr_pred (by omega)]
    simp only [exec, e, slot_addr G.stack (show k < E.slots by simp only [k]; omega), size, Option.bind_some,
      branch_rel hfb (show 87 + 5 < 2 ^ 31 by omega), Option.map_some]; rfl)
  have mem₁₄ : ∀ j, j ≠ k → q₁₄.mem j = q₇.mem j := by
    intro j hj
    simp [q₁₄, q₁₃, q₁₂, q₁₁, q₁₀, q₉, q₈, Mach.write, Mach.set, Mach.goto, hj]
  have enter := s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans (s₈.trans (s₉.trans
    (s₁₀.trans (s₁₁.trans (s₁₂.trans (s₁₃.trans s₁₄))))))))))))
  simp only [runFn, h.entry, h.arity, ite_true] at he
  cases hx : eval p E.ctx n depth fn.body
      { locals := args ++ List.replicate (fn.locals - fn.arity) 0#64, fuel := fuel } with
  | none => simp [hx] at he
  | some q =>
    obtain ⟨r, s'⟩ := q
    obtain ⟨m₁, r₁, upper₁, post₁⟩ := sim_fn G (simulation G n).1 main fn depth args fuel r s' k q₁₄ h.entry
      h.arity hx (by simp only [k]; omega) (by simp only [k]; omega) rfl rfl
      (by show q₇.mem (K + 9) = _; rw [mem₇ _ (by omega), h.fuel])
      (by show q₇.mem (K + 10) = _; rw [mem₇ _ (by omega), h.depth])
      (by show q₇.mem (K + 7) = _; rw [mem₇ _ (by omega), h.ctxPtr])
      (by show q₇.mem (K + 8) = _; rw [mem₇ _ (by omega), h.ctxLen]) rfl
      (by
        intro i w hi
        have hi' := (List.getElem?_eq_some_iff.mp hi).1
        have ha := h.arity
        have e : k + 1 + (fn.arity - 1 - i) = K - 1 - i := by simp only [k]; omega
        rw [e, mem₁₄ _ (by simp only [k]; omega), mem₇ _ (by omega)]
        exact h.args i w hi)
    have block₁ : ∀ j, K ≤ j → m₁.mem j = q₇.mem j := by
      intro j hj
      rw [upper₁ j (by simp only [k]; omega), mem₁₄ j (by simp only [k]; omega)]
    have saved₁ : ∀ i, (hi : i < 7) → m₁.mem (K + i) =
        m.regs ([Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15][i]'hi) :=
      fun i hi => by rw [block₁ _ (by omega), saved₇ i hi]
    cases ht : r.isTrap with
    | some tr =>
      have hr : r = .trap tr := by cases r <;> simp_all [Res.isTrap]
      subst hr
      simp only [hx, Option.some.injEq] at he
      subst he
      obtain ⟨pc₁, r15₁, rbx₁⟩ := post₁
      obtain ⟨is, b₀⟩ := trap_at at_ tr
      let u₁ := (m₁.set .rax (BitVec.ofNat 64 tr.code)).goto (trapPos tr + 10)
      have t₁ : Reach E m₁ u₁ := .one b₀ pc₁ rfl
      have t₂ := jmp_to (m := u₁) (b₀.tail : At E (trapPos tr + 10) _) G.small rfl rfl
        (show finishPos < 2 ^ 31 by decide)
      obtain ⟨m₂, r₂, ret₂, saved₂, status₂, left₂, rest₂⟩ := run_finish (m₀ := m) (left := s'.fuel) G at_ rfl
        (show (u₁.goto finishPos).regs .r15 = _ from r15₁) rbx₁ saved₁
      have reach := enter.trans (r₁.trans (t₁.trans (t₂.trans r₂)))
      have status : m₂.mem (K + 11) = BitVec.ofNat 64 tr.code := status₂
      have reports : Reports K m₂ (.trap tr s'.fuel) := ⟨status, left₂⟩
      refine ⟨m₂, reach, ret₂.1, ret₂.2, saved₂, reports, ?_⟩
      intro j hj
      simp only [blockWords] at hj
      rw [rest₂ j (by omega) (by omega)]
      show m₁.mem j = _
      rw [block₁ j (by omega), mem₇ j (by omega)]
    | none =>
      have hout : out = .value r.returned s'.fuel := by
        cases r <;> simp_all [Res.returned, Res.isTrap]
      subst hout
      rw [ht] at post₁
      obtain ⟨pc₁, rax₁, _, _, rbx₁, _, _, _, r15₁⟩ := post₁
      have hret : q₁₄.mem k = E.codeBase + BitVec.ofNat 64 92 := by simp [q₁₄, Mach.write, Mach.set, Mach.goto]
      rw [hret, return_address E.codeBase (by decide)] at pc₁
      have c₁₂ : E.addr K + (words 12).signExtend 64 = E.addr (K + 12) := cell 12 (by decide)
      let u₁ := (m₁.write (K + 12) r.returned).goto 99
      have t₁ : Reach E m₁ u₁ := .one a₁₄ pc₁ (by
        simp only [exec, Base.reg, r15₁, rax₁, c₁₂, slot 12 (by decide), Option.map_some, size]; rfl)
      let u₂ := (u₁.set .rax 0#64).goto 109
      have t₂ : Reach E u₁ u₂ := .one a₁₅ rfl rfl
      obtain ⟨m₂, r₂, ret₂, saved₂, status₂, left₂, rest₂⟩ := run_finish (m₀ := m) (m := u₂) (left := s'.fuel) G at_
        rfl r15₁ rbx₁ (fun i hi => by
          show u₁.mem (K + i) = _
          rw [← saved₁ i hi]
          simp only [u₁, Mach.write, Mach.goto]
          rw [ite_eq_right (by omega)])
      have reach := enter.trans (r₁.trans (t₁.trans (t₂.trans r₂)))
      have status : m₂.mem (K + 11) = 0#64 := status₂
      refine ⟨m₂, reach, ret₂.1, ret₂.2, saved₂, ⟨status, ?_, left₂⟩, ?_⟩
      · rw [rest₂ _ (by omega) (by omega)]
        show u₁.mem (K + 12) = _
        simp [u₁, Mach.write, Mach.goto]
      · intro j hj
        simp only [blockWords] at hj
        rw [rest₂ j (by omega) (by omega)]
        show u₁.mem j = _
        simp only [u₁, Mach.write, Mach.goto]
        rw [ite_eq_right (by omega), block₁ j (by omega), mem₇ j (by omega)]

/-- **Correctness, termination and containment of the generated machine code.**

For every well-formed program and every input there is exactly one interpreter outcome, and
the bytes from `assemble` run from the host call to the final `ret` without a fault and
report that outcome. A fault would be any access outside the stack region and the context,
any undecodable instruction or any branch on an undefined flag. -/
theorem jit_correct {main : Nat} {fn : Fn} {args : List Word} {fuel depth : Word} {m : Mach}
    (wf : p.wf = true) (h : HostCall E p K main fn args fuel depth m) :
    ∃ out, (∃ n, runFn p E.ctx main args fuel depth n = some out) ∧
      (∀ n other, runFn p E.ctx main args fuel depth n = some other → other = out) ∧
      ∃ m', Reach E m m' ∧ Returned E K out m m' := by
  obtain ⟨n, out, he⟩ := runFn_total (ctx := E.ctx) wf h.entry args h.arity fuel depth
  exact ⟨out, ⟨n, he⟩, fun n' other ho => runFn_unique ho he, compiler_correct h he⟩

/-- The premises of `jit_correct` are satisfiable for every assembled program and input, given
enough stack. -/
theorem host_call_exists {main : Nat} {fn : Fn} {args : List Word} {ctx code : List Byte}
    {fuel depth : Word} (hcode : assemble p main = some code) (entry : p[main]? = some fn)
    (arity : args.length = fn.arity) (room : fn.arity + p.frame * (depth.toNat + 1) ≤ K)
    (small : 8 * (code.length + 1) + 8 * (K + blockWords) + ctx.length ≤ addressLimit) :
    ∃ E m, E.ctx = ctx ∧ HostCall E p K main fn args fuel depth m := by
  let E : Env := {
    code := code, codeBase := 8#64, stackBase := 8 * (code.length + 1), slots := K + blockWords
    ctxBase := BitVec.ofNat 64 (8 * (code.length + 1) + 8 * (K + blockWords)), ctx := ctx }
  have codeBase : E.codeBase.toNat = 8 := rfl
  have ctxBase : E.ctxBase.toNat = 8 * (code.length + 1) + 8 * (K + blockWords) := by
    simp only [E, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [addressLimit] at small; omega)
  let m : Mach := {
    pc := 0, regs := fun r => if r = .rdi then E.addr K else 0#64, cf := none, zf := none
    mem := fun k =>
      if k = K + 7 then E.ctxBase
      else if k = K + 8 then BitVec.ofNat 64 ctx.length
      else if k = K + 9 then fuel
      else if k = K + 10 then depth
      else args[K - 1 - k]?.getD 0#64 }
  refine ⟨E, m, rfl, {
    code := hcode, entry := entry, arity := arity
    stack := by show 8 * (code.length + 1) + 8 * (K + blockWords) ≤ addressLimit; omega
    aligned := ⟨code.length + 1, rfl⟩
    block := Nat.le_refl _
    room := room
    ctxFit := by rw [ctxBase]; exact small
    codeFit := by rw [codeBase]; show 8 + code.length ≤ addressLimit; omega
    ctxApart := .inl (by rw [ctxBase]; exact Nat.le_refl _)
    codeApart := .inr (by rw [codeBase]; show 8 + code.length ≤ 8 * (code.length + 1); omega)
    ctxCodeApart := .inr (by rw [ctxBase, codeBase]; show 8 + code.length ≤ _; omega)
    returnFit := by show 0 + 8 ≤ 2 ^ 47; omega
    returnApart := .inr (by show 0 + 8 ≤ 8 * (code.length + 1); omega)
    pc := rfl, rdi := rfl
    ctxPtr := by simp [m]
    ctxLen := by simp [m, E]
    fuel := by simp [m]
    depth := by simp [m]
    args := ?_ }⟩
  intro i w hi
  have hlt : i < args.length := by
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hi
    exact h
  have back : K - 1 - (K - 1 - i) = i := by omega
  simp only [m]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), back, hi]
  rfl

end

end BloodJit
