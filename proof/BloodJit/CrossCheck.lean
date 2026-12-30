import BloodJit.X86

/-!
# A second opinion on the arithmetic of the machine

The proof trusts `BloodJit.exec` as a description of the processor. This file compares its
results, flags and conditions with those of the x86-64 model in Anthropic's Rattle repository,
which its authors test against hardware. The section `Rattle` repeats the definitions that matter
here from https://github.com/anthropics/rattle, commit 3237c1496bb7566637d2bacf51c67d8c984d4e56,
files `X86/Base/Bits.lean`, `X86/Arith/Scalar.lean`, `X86/Insn/General/Arithmetic.lean` and
`X86/Insn/General/Shift.lean` below `x86-model/x86/lean`. They are transcribed and reduced to
unsigned operations, the size of 64 bits and the flags CF and ZF, not imported.

Copyright 2026 Anthropic PBC for these definitions, SPDX-License-Identifier: Apache-2.0.

Decoding, memory, the stack and jumps are not compared.
-/

namespace BloodJit.CrossCheck

section Rattle

variable {n : Nat}

structure Flags where
  cf : Bool
  zf : Bool

def bit (x : BitVec n) (i : Nat) : Bool := x.getLsbD i

def msb (x : BitVec n) : Bool := bit x (n - 1)

def zext (m : Nat) (x : BitVec n) : BitVec m := x.setWidth m

def slice (x : BitVec n) (lo len : Nat) : BitVec len := zext len (x >>> lo)

def resultFlags (x : BitVec n) (f : Flags) : Flags := { f with zf := x == 0#n }

def addFlags (a b x : BitVec n) (f : Flags) : Flags :=
  { resultFlags x f with cf := msb ((a &&& b) ||| ((a ||| b) &&& ~~~x)) }

def subFlags (a b x : BitVec n) (f : Flags) : Flags :=
  { resultFlags x f with cf := msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& x)) }

def logicFlags (x : BitVec n) (f : Flags) : Flags := { resultFlags x f with cf := false }

def overflows (m : Nat) (x : BitVec n) : Bool := zext n (zext m x) != x

def product (a b : BitVec n) : BitVec (2 * n) := zext (2 * n) a * zext (2 * n) b

/-- The number of places by which a shift of 64 bits moves for the register CL. -/
def shiftCount (cl : BitVec 8) : Nat := (slice cl 0 6).toNat

def shiftLeft (a : BitVec n) (k : Nat) : BitVec n := a <<< min k n

def shiftRight (a : BitVec n) (k : Nat) : BitVec n := a >>> k

def holds (f : Flags) : Cond → Bool
  | .b => f.cf
  | .ae => !f.cf
  | .e => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a => !(f.cf || f.zf)

/-- Quotient and remainder of `high ++ low`, or `none` for a divide error. -/
def divide (high low b : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let dividend := zext (2 * 64 + 1) (high ++ low)
  let divisor := zext (2 * 64 + 1) b
  if b.toNat == 0 || overflows 64 (dividend / divisor) then none
  else some (zext 64 (dividend / divisor), zext 64 (dividend % divisor))

end Rattle

/-- The flags that our machine claims to know have the values in `f`. -/
def Agree (m : Mach) (f : Flags) : Prop :=
  (∀ v, m.cf = some v → v = f.cf) ∧ (∀ v, m.zf = some v → v = f.zf)

theorem carry_add (a b : Word) :
    decide (2 ^ 64 ≤ a.toNat + b.toNat) = msb ((a &&& b) ||| ((a ||| b) &&& ~~~(a + b))) := by
  have top : decide (2 ^ 64 ≤ a.toNat + b.toNat) = BitVec.carry 64 a b false := by
    simp [BitVec.carry, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  rw [top, BitVec.carry_succ]
  simp only [msb, bit, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, Nat.reduceSub,
    BitVec.getLsbD_add (show 63 < 64 by decide)]
  cases a.getLsbD 63 <;> cases b.getLsbD 63 <;> cases BitVec.carry 63 a b false <;> rfl

theorem carry_sub (a b : Word) :
    decide (a.toNat < b.toNat) = msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a - b))) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + b := ⟨a - b, (BitVec.sub_add_cancel a b).symm⟩
  have borrow : decide ((x + b).toNat < b.toNat) = BitVec.carry 64 x b false := by
    simp only [BitVec.carry, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt b.isLt, BitVec.toNat_add]
    have := x.isLt
    have := b.isLt
    apply decide_eq_decide.mpr
    simp only [Bool.toNat_false]
    omega
  rw [borrow, BitVec.carry_succ, BitVec.add_sub_cancel]
  simp only [msb, bit, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, Nat.reduceSub,
    BitVec.getLsbD_add (show 63 < 64 by decide)]
  cases x.getLsbD 63 <;> cases b.getLsbD 63 <;> cases BitVec.carry 63 x b false <;> rfl

/-- The result of an operation on two registers, or `none` if it only sets flags. -/
def aluResult (a b : Word) : Alu → Option Word
  | .add => some (a + b)
  | .sub => some (a - b)
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .cmp => none

def aluFlags (a b : Word) (f : Flags) : Alu → Flags
  | .add => addFlags a b (a + b) f
  | .sub | .cmp => subFlags a b (a - b) f
  | .and => logicFlags (a &&& b) f
  | .or => logicFlags (a ||| b) f
  | .xor => logicFlags (a ^^^ b) f

theorem alu_agrees (E : Env) (op : Alu) (d s : Reg) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E (.alu op d s) next m = some m' ∧
      m'.regs d = (aluResult (m.regs d) (m.regs s) op).getD (m.regs d) ∧
      Agree m' (aluFlags (m.regs d) (m.regs s) f op) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · cases op <;> simp [execAlu, Mach.goto, Mach.flags, Mach.set, aluResult]
  · cases op <;> simp [execAlu, Agree, Mach.goto, Mach.flags, Mach.set, aluFlags, addFlags, subFlags,
      logicFlags, resultFlags, ← carry_add, ← carry_sub]

theorem test_agrees (E : Env) (x y : Reg) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E (.test x y) next m = some m' ∧ m'.regs = m.regs ∧
      Agree m' (logicFlags (m.regs x &&& m.regs y) f) :=
  ⟨_, rfl, rfl, by simp [Agree, Mach.goto, Mach.flags, logicFlags, resultFlags]⟩

theorem addImm_agrees (E : Env) (d : Reg) (imm : BitVec 32) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E (.addImm d imm) next m = some m' ∧ m'.regs d = m.regs d + imm.signExtend 64 ∧
      Agree m' (addFlags (m.regs d) (imm.signExtend 64) (m.regs d + imm.signExtend 64) f) :=
  ⟨_, rfl, by simp [Mach.goto, Mach.flags, Mach.set],
    by simp [Agree, Mach.goto, Mach.flags, Mach.set, addFlags, resultFlags, ← carry_add]⟩

theorem subImm_agrees (E : Env) (d : Reg) (imm : BitVec 32) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E (.subImm d imm) next m = some m' ∧ m'.regs d = m.regs d - imm.signExtend 64 ∧
      Agree m' (subFlags (m.regs d) (imm.signExtend 64) (m.regs d - imm.signExtend 64) f) :=
  ⟨_, rfl, by simp [Mach.goto, Mach.flags, Mach.set],
    by simp [Agree, Mach.goto, Mach.flags, Mach.set, subFlags, resultFlags, ← carry_sub]⟩

theorem product_toNat (a b : Word) : (product a b).toNat = a.toNat * b.toNat := by
  have small : a.toNat * b.toNat < 2 ^ (2 * 64) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' a.isLt b.isLt) (by decide)
  simp only [product, zext, BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by have := a.isLt; omega),
    Nat.mod_eq_of_lt (a := b.toNat) (by have := b.isLt; omega), Nat.mod_eq_of_lt small]

theorem overflows_iff {n : Nat} (x : BitVec n) (h : 64 ≤ n) : overflows 64 x = decide (2 ^ 64 ≤ x.toNat) := by
  have wide : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  have low : x.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have same : zext n (zext 64 x) = x ↔ x.toNat < 2 ^ 64 := by
    rw [← BitVec.toNat_inj]
    simp only [zext, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low wide)]
    constructor
    · intro e; omega
    · exact Nat.mod_eq_of_lt
  by_cases e : x.toNat < 2 ^ 64
  · simp [overflows, same.mpr e, e]
  · have : zext n (zext 64 x) ≠ x := fun q => e (same.mp q)
    simp [overflows, this, Nat.not_lt.mp e]

theorem mul_agrees (E : Env) (s : Reg) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E (.mul s) next m = some m' ∧
      m'.regs .rax = slice (product (m.regs .rax) (m.regs s)) 0 64 ∧
      m'.regs .rdx = slice (product (m.regs .rax) (m.regs s)) 64 64 ∧
      Agree m' { f with cf := overflows 64 (product (m.regs .rax) (m.regs s)) } := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [Mach.goto, Mach.flags, Mach.set, slice, zext, product_toNat]
  · apply BitVec.eq_of_toNat_eq
    simp [Mach.goto, Mach.flags, Mach.set, slice, zext, product_toNat, Nat.shiftRight_eq_div_pow]
  · simp [Agree, Mach.goto, Mach.flags, Mach.set, overflows_iff, product_toNat]

/-- Our machine faults exactly where the processor raises a divide error. -/
theorem div_agrees (E : Env) (s : Reg) (next : Nat) (m : Mach) :
    (exec E (.div s) next m).map (fun m' => (m'.regs .rax, m'.regs .rdx)) =
      divide (m.regs .rdx) (m.regs .rax) (m.regs s) := by
  have high := (m.regs .rdx).isLt
  have low := (m.regs .rax).isLt
  have divisor := (m.regs s).isLt
  have joined : (m.regs .rdx ++ m.regs .rax).toNat = (m.regs .rdx).toNat * 2 ^ 64 + (m.regs .rax).toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt low]
  have wide : (zext (2 * 64 + 1) (m.regs .rdx ++ m.regs .rax)).toNat =
      (m.regs .rdx).toNat * 2 ^ 64 + (m.regs .rax).toNat := by
    simp only [zext, BitVec.toNat_setWidth, joined]
    omega
  have small : (zext (2 * 64 + 1) (m.regs s)).toNat = (m.regs s).toNat := by
    simp only [zext, BitVec.toNat_setWidth]
    omega
  simp only [exec, divide, overflows_iff _ (show 64 ≤ 2 * 64 + 1 by decide), BitVec.toNat_udiv, wide, small]
  by_cases zero : (m.regs s).toNat = 0
  · simp [zero]
  · by_cases large : 2 ^ 64 ≤ ((m.regs .rdx).toNat * 2 ^ 64 + (m.regs .rax).toNat) / (m.regs s).toNat
    · simp [zero, large]
    · rw [ite_eq_right (by simp only [not_or]; exact ⟨zero, large⟩), ite_eq_right (by simp [zero, large])]
      refine congrArg some (Prod.ext ?_ ?_) <;> apply BitVec.eq_of_toNat_eq
      · show (BitVec.ofNat 64 _).toNat = (BitVec.setWidth 64 _).toNat
        rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, wide, small, BitVec.toNat_ofNat]
      · show (BitVec.ofNat 64 _).toNat = (BitVec.setWidth 64 _).toNat
        rw [BitVec.toNat_setWidth, BitVec.toNat_umod, wide, small, BitVec.toNat_ofNat]

/-- The processor leaves the flags undefined after a division, and our machine claims neither. -/
theorem div_flags (E : Env) (s : Reg) (next : Nat) (m m' : Mach)
    (h : exec E (.div s) next m = some m') : m'.cf = none ∧ m'.zf = none := by
  simp only [exec] at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

theorem shiftCount_eq (rcx : Word) : shiftCount (zext 8 rcx) = rcx.toNat % 64 := by
  simp only [shiftCount, slice, zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
  omega

theorem shl_agrees (E : Env) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E .shl next m = some m' ∧
      m'.regs .rax = shiftLeft (m.regs .rax) (shiftCount (zext 8 (m.regs .rcx))) ∧ Agree m' f := by
  refine ⟨_, rfl, ?_, by simp [Agree, Mach.goto, Mach.flags]⟩
  rw [shiftCount_eq, shiftLeft, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]
  simp [Mach.goto, Mach.flags, Mach.set]

theorem shr_agrees (E : Env) (next : Nat) (m : Mach) (f : Flags) :
    ∃ m', exec E .shr next m = some m' ∧
      m'.regs .rax = shiftRight (m.regs .rax) (shiftCount (zext 8 (m.regs .rcx))) ∧ Agree m' f := by
  refine ⟨_, rfl, ?_, by simp [Agree, Mach.goto, Mach.flags]⟩
  rw [shiftCount_eq, shiftRight]
  simp [Mach.goto, Mach.flags, Mach.set]

theorem cond_agrees (c : Cond) (m : Mach) (f : Flags) (h : Agree m f) (v : Bool)
    (known : c.holds m = some v) : v = holds f c := by
  obtain ⟨hc, hz⟩ := h
  cases ec : m.cf <;> cases ez : m.zf <;> cases c <;>
    simp_all [Cond.holds, holds]

end BloodJit.CrossCheck
