/-!
# The x86-64 subset

Instruction encodings, a decoder for raw bytes and a small-step machine.
Any access outside the stack region or the read-only context, any branch on an
undefined flag and any undecodable byte is a fault (`none`).
-/

namespace BloodJit

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

inductive Reg
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

namespace Reg

def num : Reg → Nat
  | rax => 0 | rcx => 1 | rdx => 2 | rbx => 3 | rsp => 4 | rbp => 5 | rsi => 6 | rdi => 7
  | r8 => 8 | r9 => 9 | r10 => 10 | r11 => 11 | r12 => 12 | r13 => 13 | r14 => 14 | r15 => 15

def ofNum : Nat → Reg
  | 0 => rax | 1 => rcx | 2 => rdx | 3 => rbx | 4 => rsp | 5 => rbp | 6 => rsi | 7 => rdi
  | 8 => r8 | 9 => r9 | 10 => r10 | 11 => r11 | 12 => r12 | 13 => r13 | 14 => r14 | _ => r15

end Reg

/-- Base registers whose `[base + disp32]` form needs no SIB byte. -/
inductive Base
  | rbp | rdi | r15
  deriving DecidableEq, Repr

def Base.reg : Base → Reg
  | rbp => .rbp | rdi => .rdi | r15 => .r15

def Base.ofNum : Nat → Option Base
  | 5 => some rbp | 7 => some rdi | 15 => some r15 | _ => none

inductive Cond
  | b | ae | e | ne | be | a
  deriving DecidableEq, Repr

def Cond.num : Cond → Nat
  | b => 2 | ae => 3 | e => 4 | ne => 5 | be => 6 | a => 7

def Cond.ofNum : Nat → Option Cond
  | 2 => some b | 3 => some ae | 4 => some e | 5 => some ne | 6 => some be | 7 => some a | _ => none

inductive Alu
  | add | or | and | sub | xor | cmp
  deriving DecidableEq, Repr

def Alu.opcode : Alu → Nat
  | add => 0x01 | or => 0x09 | and => 0x21 | sub => 0x29 | xor => 0x31 | cmp => 0x39

def Alu.ofOpcode : Nat → Option Alu
  | 0x01 => some add | 0x09 => some or | 0x21 => some and
  | 0x29 => some sub | 0x31 => some xor | 0x39 => some cmp | _ => none

inductive Instr
  | movImm (d : Reg) (imm : Word)
  | movRR (d s : Reg)
  | load (d : Reg) (b : Base) (disp : BitVec 32)
  | store (b : Base) (disp : BitVec 32) (s : Reg)
  | lea (d : Reg) (b : Base) (disp : BitVec 32)
  | push (r : Reg)
  | pop (r : Reg)
  | alu (op : Alu) (d s : Reg)
  | test (x y : Reg)
  | addImm (d : Reg) (imm : BitVec 32)
  | subImm (d : Reg) (imm : BitVec 32)
  | mul (s : Reg)
  | div (s : Reg)
  | shl
  | shr
  | loadCtx
  | setcc (c : Cond)
  | jmp (rel : BitVec 32)
  | jcc (c : Cond) (rel : BitVec 32)
  | call (rel : BitVec 32)
  | ret
  deriving DecidableEq, Repr

/-! ## Encoding -/

def byteAt {n : Nat} (w : BitVec n) (i : Nat) : Byte := w.extractLsb' (8 * i) 8

def le32 (w : BitVec 32) : List Byte := [byteAt w 0, byteAt w 1, byteAt w 2, byteAt w 3]

def le64 (w : Word) : List Byte :=
  [byteAt w 0, byteAt w 1, byteAt w 2, byteAt w 3, byteAt w 4, byteAt w 5, byteAt w 6, byteAt w 7]

def rexW (reg rm : Reg) : Byte := BitVec.ofNat 8 (0x48 + 4 * (reg.num / 8) + rm.num / 8)

def modRM (mod : Nat) (reg rm : Nat) : Byte := BitVec.ofNat 8 (64 * mod + 8 * (reg % 8) + rm % 8)

def encode : Instr → List Byte
  | .movImm d imm => rexW .rax d :: BitVec.ofNat 8 (0xB8 + d.num % 8) :: le64 imm
  | .movRR d s => [rexW s d, 0x89#8, modRM 3 s.num d.num]
  | .load d b disp => rexW d b.reg :: 0x8B#8 :: modRM 2 d.num b.reg.num :: le32 disp
  | .store b disp s => rexW s b.reg :: 0x89#8 :: modRM 2 s.num b.reg.num :: le32 disp
  | .lea d b disp => rexW d b.reg :: 0x8D#8 :: modRM 2 d.num b.reg.num :: le32 disp
  | .push r => [BitVec.ofNat 8 (0x40 + r.num / 8), BitVec.ofNat 8 (0x50 + r.num % 8)]
  | .pop r => [BitVec.ofNat 8 (0x40 + r.num / 8), BitVec.ofNat 8 (0x58 + r.num % 8)]
  | .alu op d s => [rexW s d, BitVec.ofNat 8 op.opcode, modRM 3 s.num d.num]
  | .test x y => [rexW y x, 0x85#8, modRM 3 y.num x.num]
  | .addImm d imm => rexW .rax d :: 0x81#8 :: modRM 3 0 d.num :: le32 imm
  | .subImm d imm => rexW .rax d :: 0x81#8 :: modRM 3 5 d.num :: le32 imm
  | .mul s => [rexW .rax s, 0xF7#8, modRM 3 4 s.num]
  | .div s => [rexW .rax s, 0xF7#8, modRM 3 6 s.num]
  | .shl => [0x48#8, 0xD3#8, 0xE0#8]
  | .shr => [0x48#8, 0xD3#8, 0xE8#8]
  | .loadCtx => [0x49#8, 0x0F#8, 0xB6#8, 0x04#8, 0x04#8]
  | .setcc c => [0x0F#8, BitVec.ofNat 8 (0x90 + c.num), 0xC0#8]
  | .jmp rel => 0xE9#8 :: le32 rel
  | .jcc c rel => 0x0F#8 :: BitVec.ofNat 8 (0x80 + c.num) :: le32 rel
  | .call rel => 0xE8#8 :: le32 rel
  | .ret => [0xC3#8]

def size : Instr → Nat
  | .movImm .. => 10
  | .movRR .. | .alu .. | .test .. | .mul _ | .div _ | .shl | .shr | .setcc _ => 3
  | .load .. | .store .. | .lea .. | .addImm .. | .subImm .. => 7
  | .push _ | .pop _ => 2
  | .loadCtx => 5
  | .jmp _ | .call _ => 5
  | .jcc .. => 6
  | .ret => 1

def encodeAll : List Instr → List Byte
  | [] => []
  | i :: is => encode i ++ encodeAll is

def encodeOnto (code : Array Byte) : List Instr → Array Byte
  | [] => code
  | i :: is => encodeOnto (code ++ encode i) is

/-- `encodeAll` without deep recursion, for long programs in the checker. -/
def encodeAllLoop (is : List Instr) : List Byte := (encodeOnto #[] is).toList

theorem encodeOnto_eq : ∀ (is : List Instr) (code : Array Byte),
    (encodeOnto code is).toList = code.toList ++ encodeAll is
  | [], code => by simp [encodeOnto, encodeAll]
  | i :: is, code => by simp [encodeOnto, encodeAll, encodeOnto_eq is]

@[csimp] theorem encodeAll_loop : @encodeAll = @encodeAllLoop := by
  funext is
  simp [encodeAllLoop, encodeOnto_eq]

def sizeAll : List Instr → Nat
  | [] => 0
  | i :: is => size i + sizeAll is

/-! ## Decoding -/

def read32 : List Byte → Option (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
  | _ => none

def read64 : List Byte → Option Word
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)
  | _ => none

/-- Instructions with a REX.W prefix and a ModRM byte. -/
def decodeModRM (r b op modrm : Nat) (rest : List Byte) : Option (Instr × Nat) :=
  let mod := modrm / 64
  let ext := modrm / 8 % 8
  let reg := Reg.ofNum (8 * r + ext)
  let rm := 8 * b + modrm % 8
  if mod = 3 then
    if op = 0x89 then some (.movRR (.ofNum rm) reg, 3)
    else if op = 0x85 then some (.test (.ofNum rm) reg, 3)
    else if op = 0x81 then
      if r = 0 then
        if ext = 0 then (read32 rest).map fun imm => (.addImm (.ofNum rm) imm, 7)
        else if ext = 5 then (read32 rest).map fun imm => (.subImm (.ofNum rm) imm, 7)
        else none
      else none
    else if op = 0xF7 then
      if r = 0 then
        if ext = 4 then some (.mul (.ofNum rm), 3)
        else if ext = 6 then some (.div (.ofNum rm), 3)
        else none
      else none
    else if op = 0xD3 then
      if r = 0 ∧ rm = 0 then
        if ext = 4 then some (.shl, 3) else if ext = 5 then some (.shr, 3) else none
      else none
    else (Alu.ofOpcode op).map fun a => (.alu a (.ofNum rm) reg, 3)
  else if mod = 2 then
    (Base.ofNum rm).bind fun base => (read32 rest).bind fun disp =>
      if op = 0x8B then some (.load reg base disp, 7)
      else if op = 0x89 then some (.store base disp reg, 7)
      else if op = 0x8D then some (.lea reg base disp, 7)
      else none
  else none

def decodeRex (w r x b : Nat) : List Byte → Option (Instr × Nat)
  | op :: rest =>
    if w = 1 then
      if op.toNat / 8 = 0xB8 / 8 then
        if r = 0 then (read64 rest).map fun imm => (.movImm (.ofNum (8 * b + op.toNat % 8)) imm, 10)
        else none
      else if op.toNat = 0x0F then
        match rest with
        | o2 :: modrm :: sib :: _ =>
          if o2.toNat = 0xB6 ∧ modrm.toNat = 0x04 ∧ sib.toNat = 0x04 ∧ r = 0 ∧ x = 0 ∧ b = 1 then
            some (.loadCtx, 5)
          else none
        | _ => none
      else
        match rest with
        | modrm :: rest => if x = 0 then decodeModRM r b op.toNat modrm.toNat rest else none
        | [] => none
    else if r = 0 ∧ x = 0 then
      if op.toNat / 8 = 0x50 / 8 then some (.push (.ofNum (8 * b + op.toNat % 8)), 2)
      else if op.toNat / 8 = 0x58 / 8 then some (.pop (.ofNum (8 * b + op.toNat % 8)), 2)
      else none
    else none
  | [] => none

def decode : List Byte → Option (Instr × Nat)
  | [] => none
  | b0 :: rest =>
    let n := b0.toNat
    if n / 16 = 4 then decodeRex (n / 8 % 2) (n / 4 % 2) (n / 2 % 2) (n % 2) rest
    else if n = 0x0F then
      match rest with
      | b1 :: rest =>
        if b1.toNat / 16 = 8 then
          (Cond.ofNum (b1.toNat % 16)).bind fun c => (read32 rest).map fun rel => (.jcc c rel, 6)
        else if b1.toNat / 16 = 9 then
          match rest with
          | modrm :: _ =>
            if modrm.toNat = 0xC0 then (Cond.ofNum (b1.toNat % 16)).map fun c => (.setcc c, 3) else none
          | [] => none
        else none
      | [] => none
    else if n = 0xE9 then (read32 rest).map fun rel => (.jmp rel, 5)
    else if n = 0xE8 then (read32 rest).map fun rel => (.call rel, 5)
    else if n = 0xC3 then some (.ret, 1)
    else none

/-! ## Machine -/

/-- Code, stack and context are separate stores here. This matches a flat memory only if the
three ranges are disjoint, which `HostCall` demands. -/
structure Env where
  code : List Byte
  codeBase : Word
  /-- Byte address of the stack region. It holds `slots` aligned 64-bit words. -/
  stackBase : Nat
  slots : Nat
  ctxBase : Word
  ctx : List Byte

/-- What the host does to answer a request: the result and its own registers when it enters
the code again. -/
structure Reply where
  value : Word
  regs : Reg → Word

/-- A flag is `none` where the model makes no claim about it, either because the processor
leaves it undefined or because its value is not needed, as after shifts. Every use of such a
flag is a fault, so a theorem about a run without faults holds for any value of the flag.
No instruction reads or changes the last two fields. They describe the host. -/
structure Mach where
  pc : Nat
  regs : Reg → Word
  cf : Option Bool
  zf : Option Bool
  mem : Nat → Word
  /-- The registers when the host last entered the code. -/
  entry : Reg → Word
  /-- The replies the host will give, in order. -/
  replies : List Reply

namespace Mach

def set (m : Mach) (r : Reg) (v : Word) : Mach :=
  { m with regs := fun q => if q = r then v else m.regs q }

def write (m : Mach) (k : Nat) (v : Word) : Mach :=
  { m with mem := fun q => if q = k then v else m.mem q }

def flags (m : Mach) (cf zf : Option Bool) : Mach := { m with cf := cf, zf := zf }

def goto (m : Mach) (pc : Nat) : Mach := { m with pc := pc }

end Mach

/-- The word slot at an address, if the access is aligned and inside the stack region. -/
def Env.slot? (E : Env) (a : Word) : Option Nat :=
  if E.stackBase ≤ a.toNat ∧ (a.toNat - E.stackBase) % 8 = 0 ∧ (a.toNat - E.stackBase) / 8 < E.slots
  then some ((a.toNat - E.stackBase) / 8) else none

/-- The byte at an address, if it lies inside the context. -/
def Env.ctxByte? (E : Env) (a : Word) : Option Byte :=
  if E.ctxBase.toNat ≤ a.toNat then E.ctx[a.toNat - E.ctxBase.toNat]? else none

def Cond.holds (c : Cond) (m : Mach) : Option Bool :=
  match c with
  | .b => m.cf
  | .ae => m.cf.map (!·)
  | .e => m.zf
  | .ne => m.zf.map (!·)
  | .be => m.cf.bind fun c => m.zf.map fun z => c || z
  | .a => m.cf.bind fun c => m.zf.map fun z => !(c || z)

def branch (next : Nat) (rel : BitVec 32) : Option Nat :=
  if 0 ≤ (next : Int) + rel.toInt then some ((next : Int) + rel.toInt).toNat else none

def execAlu (op : Alu) (d s : Reg) (m : Mach) : Mach :=
  let a := m.regs d
  let b := m.regs s
  let logic (v : Word) := (m.set d v).flags (some false) (some (v == 0#64))
  match op with
  | .add => (m.set d (a + b)).flags (some (decide (2 ^ 64 ≤ a.toNat + b.toNat))) (some (a + b == 0#64))
  | .sub => (m.set d (a - b)).flags (some (decide (a.toNat < b.toNat))) (some (a - b == 0#64))
  | .cmp => m.flags (some (decide (a.toNat < b.toNat))) (some (a - b == 0#64))
  | .and => logic (a &&& b)
  | .or => logic (a ||| b)
  | .xor => logic (a ^^^ b)

def exec (E : Env) (i : Instr) (next : Nat) (m : Mach) : Option Mach :=
  let rsp := m.regs .rsp
  let rax := m.regs .rax
  match i with
  | .movImm d imm => some ((m.set d imm).goto next)
  | .movRR d s => some ((m.set d (m.regs s)).goto next)
  | .load d b disp =>
    (E.slot? (m.regs b.reg + disp.signExtend 64)).map fun k => (m.set d (m.mem k)).goto next
  | .store b disp s =>
    (E.slot? (m.regs b.reg + disp.signExtend 64)).map fun k => (m.write k (m.regs s)).goto next
  | .lea d b disp => some ((m.set d (m.regs b.reg + disp.signExtend 64)).goto next)
  | .push r => (E.slot? (rsp - 8#64)).map fun k => ((m.write k (m.regs r)).set .rsp (rsp - 8#64)).goto next
  | .pop r => (E.slot? rsp).map fun k => ((m.set .rsp (rsp + 8#64)).set r (m.mem k)).goto next
  | .alu op d s => some ((execAlu op d s m).goto next)
  | .test x y => some ((m.flags (some false) (some (m.regs x &&& m.regs y == 0#64))).goto next)
  | .addImm d imm =>
    let b := imm.signExtend 64
    some (((m.set d (m.regs d + b)).flags (some (decide (2 ^ 64 ≤ (m.regs d).toNat + b.toNat)))
      (some (m.regs d + b == 0#64))).goto next)
  | .subImm d imm =>
    let b := imm.signExtend 64
    some (((m.set d (m.regs d - b)).flags (some (decide ((m.regs d).toNat < b.toNat)))
      (some (m.regs d - b == 0#64))).goto next)
  | .mul s =>
    let product := rax.toNat * (m.regs s).toNat
    some ((((m.set .rax (BitVec.ofNat 64 product)).set .rdx (BitVec.ofNat 64 (product / 2 ^ 64))).flags
      (some (decide (2 ^ 64 ≤ product))) none).goto next)
  | .div s =>
    let dividend := (m.regs .rdx).toNat * 2 ^ 64 + rax.toNat
    let divisor := (m.regs s).toNat
    if divisor = 0 ∨ 2 ^ 64 ≤ dividend / divisor then none
    else some ((((m.set .rax (BitVec.ofNat 64 (dividend / divisor))).set .rdx
      (BitVec.ofNat 64 (dividend % divisor))).flags none none).goto next)
  | .shl => some (((m.set .rax (rax <<< ((m.regs .rcx).toNat % 64))).flags none none).goto next)
  | .shr => some (((m.set .rax (rax >>> ((m.regs .rcx).toNat % 64))).flags none none).goto next)
  | .loadCtx =>
    (E.ctxByte? (m.regs .r12 + rax)).map fun v => (m.set .rax (v.setWidth 64)).goto next
  | .setcc c =>
    (c.holds m).map fun v => (m.set .rax ((rax &&& ~~~0xFF#64) ||| (BitVec.ofBool v).setWidth 64)).goto next
  | .jmp rel => (branch next rel).map m.goto
  | .jcc c rel =>
    (c.holds m).bind fun v => if v then (branch next rel).map m.goto else some (m.goto next)
  | .call rel =>
    (E.slot? (rsp - 8#64)).bind fun k => (branch next rel).map fun target =>
      ((m.write k (E.codeBase + BitVec.ofNat 64 next)).set .rsp (rsp - 8#64)).goto target
  | .ret =>
    (E.slot? rsp).map fun k => (m.set .rsp (rsp + 8#64)).goto (m.mem k - E.codeBase).toNat

def step (E : Env) (m : Mach) : Option Mach :=
  (decode (E.code.drop m.pc)).bind fun (i, n) => exec E i (m.pc + n) m

/-! ## Decoding inverts encoding -/

theorem encode_length (i : Instr) : (encode i).length = size i := by cases i <;> rfl

theorem encodeAll_length (is : List Instr) : (encodeAll is).length = sizeAll is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [encodeAll, sizeAll, encode_length, ih]

theorem encodeAll_append (a b : List Instr) : encodeAll (a ++ b) = encodeAll a ++ encodeAll b := by
  induction a with
  | nil => rfl
  | cons i is ih => simp [encodeAll, ih]

theorem sizeAll_append (a b : List Instr) : sizeAll (a ++ b) = sizeAll a + sizeAll b := by
  induction a with
  | nil => simp [sizeAll]
  | cons i is ih => simp [sizeAll, ih, Nat.add_assoc]

theorem read32_le32 (w : BitVec 32) (rest : List Byte) : read32 (le32 w ++ rest) = some w := by
  simp only [le32, List.cons_append, read32, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteAt, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals
    rw [decide_eq_true (by omega), Bool.true_and]
    exact congrArg w.getLsbD (by omega)

theorem read64_le64 (w : Word) (rest : List Byte) : read64 (le64 w ++ rest) = some w := by
  simp only [le64, List.cons_append, read64, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteAt, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals
    rw [decide_eq_true (by omega), Bool.true_and]
    exact congrArg w.getLsbD (by omega)

end BloodJit
