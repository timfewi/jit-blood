import BloodJit.Host

/-!
# Code layout and address arithmetic
-/

namespace BloodJit

/-! ## Code sizes -/

theorem size_opCode (F : Labels) (op : BinOp) (pos : Nat) : sizeAll (opCode F op pos) = opLen op := by
  cases op <;> rfl

theorem size_rightCode (F : Labels) (y : Tm) (codeY : List Instr) :
    sizeAll (rightCode F y codeY) = rightLen y (sizeAll codeY) := by
  cases y <;> simp [rightCode, rightLen, atom?, atomLen?, sizeAll, sizeAll_append, size] <;> omega

mutual

theorem size_compile (F : Labels) : ∀ (tm : Tm) (t pos kb kc : Nat),
    sizeAll (compile F tm t pos kb kc) = len tm
  | .lit _, _, _, _, _ => rfl
  | .var _, _, _, _, _ => rfl
  | .ctxLen, _, _, _, _ => rfl
  | .ctxAt e, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compile F e]
  | .bin op x y, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, size_rightCode, size_opCode, size_compile F x, size_compile F y]
  | .set i e, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compile F e]
  | .seq x y, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, size_compile F x, size_compile F y]
  | .ite c x y, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compileCnd F c, size_compile F x,
      size_compile F y]
  | .loop c b, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compileCnd F c, size_compile F b]
    omega
  | .ret e, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compile F e]
  | .brk, _, _, _, _ => rfl
  | .cont, _, _, _, _ => rfl
  | .stop _, _, _, _, _ => rfl
  | .call f args, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compileArgs F args]
  | .host f args, t, pos, kb, kc => by
    simp [compile, len, sizeAll_append, sizeAll, size, size_compileArgs F args]

theorem size_compileArgs (F : Labels) : ∀ (args : List Tm) (t pos kb kc : Nat),
    sizeAll (compileArgs F args t pos kb kc) = lenArgs args
  | [], _, _, _, _ => rfl
  | e :: es, t, pos, kb, kc => by
    simp [compileArgs, lenArgs, sizeAll_append, sizeAll, size, size_compile F e, size_compileArgs F es]

theorem size_compileCnd (F : Labels) : ∀ (c : Cnd) (t pos kb kc no : Nat),
    sizeAll (compileCnd F c t pos kb kc no) = lenCnd c
  | .tm e, t, pos, kb, kc, no => by
    simp [compileCnd, lenCnd, sizeAll_append, sizeAll, size, size_compile F e]
  | .cmp c x y, t, pos, kb, kc, no => by
    simp [compileCnd, lenCnd, sizeAll_append, size_rightCode, sizeAll, size, size_compile F x,
      size_compile F y]
  | .and a b, t, pos, kb, kc, no => by
    simp [compileCnd, lenCnd, sizeAll_append, size_compileCnd F a, size_compileCnd F b]

end

/-! ## Code at a position -/

def At (E : Env) (pos : Nat) (is : List Instr) : Prop :=
  ∃ rest, E.code.drop pos = encodeAll is ++ rest

theorem At.left {E pos a b} (h : At E pos (a ++ b)) : At E pos a := by
  obtain ⟨rest, h⟩ := h
  exact ⟨encodeAll b ++ rest, by rw [h, encodeAll_append, List.append_assoc]⟩

theorem At.right {E pos a b} (h : At E pos (a ++ b)) : At E (pos + sizeAll a) b := by
  obtain ⟨rest, h⟩ := h
  refine ⟨rest, ?_⟩
  rw [← List.drop_drop, h, encodeAll_append, List.append_assoc, ← encodeAll_length,
    List.drop_left]

theorem At.tail {E pos i is} (h : At E pos (i :: is)) : At E (pos + size i) is := by
  have := At.right (a := [i]) (b := is) h
  simpa [sizeAll] using this

theorem At.bound {E pos is} (h : At E pos is) (ne : 0 < sizeAll is) :
    pos + sizeAll is ≤ E.code.length := by
  obtain ⟨rest, h⟩ := h
  have := congrArg List.length h
  simp [encodeAll_length] at this
  omega

theorem size_pos (i : Instr) : 0 < size i := by cases i <;> simp [size]

theorem At.next {E pos i is} (h : At E pos (i :: is)) : pos + size i ≤ E.code.length := by
  have := h.bound (by simp only [sizeAll]; have := size_pos i; omega)
  simp only [sizeAll] at this
  omega

theorem step_at {E : Env} {m : Mach} {pos i is} (h : At E pos (i :: is)) (hp : m.pc = pos) :
    step E m = exec E i (pos + size i) m := by
  obtain ⟨rest, h⟩ := h
  simp only [step, hp, h, encodeAll, List.append_assoc, decode_encode, Option.bind_some]

theorem Reach.one {E : Env} {m m' : Mach} {pos i is} (h : At E pos (i :: is)) (hp : m.pc = pos)
    (he : exec E i (pos + size i) m = some m') : Reach E m m' :=
  .head (next_step (by rw [step_at h hp, he])) (.refl _)

/-! ## Branches -/

theorem toInt_ofInt32 {x : Int} (h : -2 ^ 31 ≤ x) (h' : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem branch_rel {target next : Nat} (ht : target < 2 ^ 31) (hn : next < 2 ^ 31) :
    branch next (rel target next) = some target := by
  have h : (rel target next).toInt = (target : Int) - next := toInt_ofInt32 (by omega) (by omega)
  have h' : (next : Int) + ((target : Int) - next) = target := by omega
  simp [branch, h, h']

/-! ## Stack addresses -/

def Env.addr (E : Env) (k : Nat) : Word := BitVec.ofNat 64 (E.stackBase + 8 * k)

theorem slot_addr {E : Env} (hs : E.stackBase + 8 * E.slots ≤ 2 ^ 64) {k : Nat} (hk : k < E.slots) :
    E.slot? (E.addr k) = some k := by
  have h : (E.addr k).toNat = E.stackBase + 8 * k := by
    simp only [Env.addr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h' : E.stackBase + 8 * k - E.stackBase = 8 * k := by omega
  have h'' : 8 * k / 8 = k := by omega
  simp only [Env.slot?, h, h', h'']
  simp [hk]

theorem addr_offset {E : Env} {b k : Nat} {n : Int} (hk : (b : Int) + n = k)
    (hn : -2 ^ 27 ≤ n) (hn' : n < 2 ^ 27) :
    E.addr b + (words n).signExtend 64 = E.addr k := by
  have h : (words n).signExtend 64 = BitVec.ofInt 64 (8 * n) := by
    rw [BitVec.signExtend, words, toInt_ofInt32 (by omega) (by omega)]
  have hb : ∀ j : Nat, E.addr j = BitVec.ofInt 64 ((E.stackBase : Int) + 8 * j) := by
    intro j
    rw [Env.addr, ← BitVec.ofInt_natCast]
    congr 1
  rw [h, hb, hb, ← BitVec.ofInt_add]
  congr 1
  omega

theorem addr_pred {E : Env} {k : Nat} (hk : 0 < k) : E.addr k - 8#64 = E.addr (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Env.addr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addr_succ {E : Env} {k : Nat} : E.addr k + 8#64 = E.addr (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Env.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## Frame slots -/

def slotIdx (arity b i : Nat) : Nat := if i < arity then b + 2 + (arity - 1 - i) else b - 1 - (i - arity)

theorem slotOff_idx {arity b i : Nat} (h : arity ≤ i → i - arity < b) :
    (b : Int) + slotOff arity i = slotIdx arity b i := by
  unfold slotOff slotIdx
  split <;> omega

theorem slotIdx_inj {arity b i j : Nat} (hi : arity ≤ i → i - arity < b)
    (hj : arity ≤ j → j - arity < b) (h : slotIdx arity b i = slotIdx arity b j) : i = j := by
  unfold slotIdx at h
  split at h <;> split at h <;> omega

end BloodJit
