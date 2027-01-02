import BloodJit.Machine

/-!
# Operators
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat} {fr : Frame}

theorem Here.trapped {t pos : Nat} {s : St} {m : Mach} (h : Here E K fr t pos s m) (tr : Trap) :
    HaltAt E K (.trap tr) s.fuel (m.goto (trapPos tr)) :=
  ⟨⟨h.rel.r15, h.rel.rbx, h.rel.session.same (fun _ _ _ => rfl) rfl rfl⟩, rfl⟩

/-- After a branch to a trap the machine reaches the code that ends the program. -/
theorem run_site {t pos : Nat} {s : St} {m : Mach} (G : Global E p K) (h : Here E K fr t pos s m)
    (tr : Trap) (next : Nat) :
    ∃ m', Reach E (m.goto (sitePos p tr next)) m' ∧ m'.mem = m.mem ∧ HaltAt E K (.trap tr) s.fuel m' := by
  rcases (G.siteAt tr next).2 with direct | ⟨w, is, at_⟩
  · exact ⟨_, .refl _, rfl, by rw [direct]; exact h.trapped tr⟩
  · generalize sitePos p tr next = q at at_
    let m₁ := ((m.goto q).set .rcx w).goto (q + 10)
    have r₁ : Reach E (m.goto q) m₁ := .one at_ rfl rfl
    have at₁ : At E (q + 10) _ := at_.tail
    have r₂ := jmp_to (m := m₁) at₁ G.small rfl rfl (trapPos_lt tr)
    exact ⟨_, r₁.trans r₂, rfl, ⟨h.rel.r15, h.rel.rbx, h.rel.session.same (fun _ _ _ => rfl) rfl rfl⟩, rfl⟩

/-- A conditional branch to a trap either traps or falls through without changing registers. -/
theorem run_guard {t pos next : Nat} {s : St} {m : Mach} {c : Cond} {tr : Trap} {bad : Bool} {is}
    (G : Global E p K) (h : Here E K fr t pos s m)
    (at_ : At E pos (.jcc c (rel (sitePos p tr next) next) :: is)) (hn : next = pos + 6)
    (hc : c.holds m = some bad) :
    ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧
      if bad then HaltAt E K (.trap tr) s.fuel m' else Here E K fr t (pos + 6) s m' ∧ m'.regs = m.regs := by
  cases bad with
  | true =>
    obtain ⟨m', r, mem, halts⟩ := run_site G h tr next
    exact ⟨m', (jcc_taken at_ G.small hn h.pc hc (G.siteAt tr next).1).trans r, mem, halts⟩
  | false => exact ⟨_, jcc_skipped at_ h.pc hc, rfl, h.goto, rfl⟩

theorem setcc_value {rax : Word} {b : Bool} (h : rax = 0#64) :
    (rax &&& ~~~0xFF#64) ||| (BitVec.ofBool b).setWidth 64 = ofBool b := by
  subst h; cases b <;> decide

theorem cmp_holds (c : Cmp) (a b : Word) (m : Mach)
    (cf : m.cf = some (decide (a.toNat < b.toNat))) (zf : m.zf = some (a - b == 0#64)) :
    c.cond.holds m = some (c.holds a b) := by
  have hz : (a - b == 0#64) = (a == b) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have h := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
      have := a.isLt; have := b.isLt
      omega
    · intro h; subst h; exact BitVec.sub_self a
  have he : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  cases c <;> simp only [Cmp.cond, Cond.holds, cf, zf, hz, Cmp.holds, Option.map_some,
    Option.bind_some, Option.some.injEq]
  · rfl
  · rw [he, Bool.eq_iff_iff]; simp; omega
  · rw [he, Bool.eq_iff_iff]; simp; omega
  · rw [Bool.eq_iff_iff]; simp

theorem neg_holds (c : Cond) (m : Mach) {b : Bool} (h : c.holds m = some b) :
    c.neg.holds m = some (!b) := by
  cases c <;> simp only [Cond.neg, Cond.holds] at h ⊢
  · simp [h]
  · cases hc : m.cf <;> simp_all
  · simp [h]
  · cases hc : m.zf <;> simp_all
  · cases hc : m.cf <;> cases hz : m.zf <;> simp_all <;> simp [← h]
  · cases hc : m.cf <;> cases hz : m.zf <;> simp_all <;> simp [← h]

/-- The operator code computes `BinOp.eval` or reaches the matching trap. -/
theorem sim_op {F : Labels} {t pos : Nat} {s : St} {m : Mach} (G : Global E p K)
    (hF : F.trapAt = sitePos p) (op : BinOp) (at_ : At E pos (opCode F op pos))
    (h : Here E K fr t pos s m) :
    ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧
      match op.eval (m.regs .rax) (m.regs .rcx) with
      | .ok w => Here E K fr t (pos + opLen op) s m' ∧ m'.regs .rax = w
      | .error tr => HaltAt E K (.trap tr) s.fuel m' := by
  have other : ∀ (d r : Reg) (v : Word), d = .rax ∨ d = .rcx ∨ d = .rdx →
      r ≠ .rax → r ≠ .rcx → r ≠ .rdx → (m.set d v).regs r = m.regs r := by
    intro d r v hd h1 h2 h3
    rcases hd with rfl | rfl | rfl <;> exact set_other ‹_›
  generalize ha : m.regs .rax = a
  generalize hb : m.regs .rcx = b
  have arith : ∀ (i : Instr) (is : List Instr) (m₁ : Mach) (bad : Bool) (w : Word),
      size i = 3 → At E pos (i :: .jcc .b (rel (sitePos p .overflow (pos + 9)) (pos + 9)) :: is) →
      exec E i (pos + 3) m = some m₁ → m₁.pc = pos + 3 → m₁.mem = m.mem →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → m₁.regs r = m.regs r) →
      m₁.cf = some bad → m₁.regs .rax = w →
      ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧
        if bad then HaltAt E K (.trap .overflow) s.fuel m'
        else Here E K fr t (pos + 9) s m' ∧ m'.regs .rax = w := by
    intro i is m₁ bad w hs hat he hpc hmem hregs hcf hw
    have hat' := hat.tail
    obtain ⟨r₁, h₁⟩ := h.scratch hat (by rw [hs]; exact he) (by rw [hs]; exact hpc) hmem hregs
    rw [hs] at h₁ hat'
    obtain ⟨m₂, r₂, hm₂, h₂⟩ := run_guard G h₁ hat' (by omega) (bad := bad) hcf
    refine ⟨m₂, r₁.trans r₂, by rw [hm₂, hmem], ?_⟩
    cases bad
    · exact ⟨h₂.1, by rw [h₂.2, hw]⟩
    · exact h₂
  have divide : ∀ is, At E pos ([.test .rcx .rcx, .jcc .e (rel (sitePos p .divZero (pos + 9)) (pos + 9)),
        .alu .xor .rdx .rdx, .div .rcx] ++ is) →
      ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧
        if b = 0#64 then HaltAt E K (.trap .divZero) s.fuel m'
        else Here E K fr t (pos + 15) s m' ∧ m'.regs .rax = BitVec.ofNat 64 (a.toNat / b.toNat) ∧
          m'.regs .rdx = BitVec.ofNat 64 (a.toNat % b.toNat) := by
    intro is hat
    have hat₁ : At E (pos + 3) _ := hat.tail
    have hat₂ : At E (pos + 9) _ := hat₁.tail
    have hat₃ : At E (pos + 12) _ := hat₂.tail
    obtain ⟨r₁, h₁⟩ := h.scratch hat (m' := (m.flags (some false) (some (b &&& b == 0#64))).goto (pos + 3))
      (by simp [exec, hb, size]) rfl rfl (fun _ _ _ _ => rfl)
    obtain ⟨m₂, r₂, hm₂, h₂⟩ := run_guard G h₁ hat₁ rfl (bad := (b == 0#64))
      (by simp [Cond.holds, Mach.flags, Mach.goto])
    by_cases hz : b = 0#64
    · simp only [hz, beq_self_eq_true, ite_true] at h₂ ⊢
      exact ⟨m₂, r₁.trans r₂, by rw [hm₂]; rfl, h₂⟩
    · have hbeq : (b == 0#64) = false := by simp [hz]
      simp only [hbeq, Bool.false_eq_true, ite_false] at h₂
      obtain ⟨h₂, regs₂⟩ := h₂
      have rax₂ : m₂.regs .rax = a := by rw [regs₂]; exact ha
      have rcx₂ : m₂.regs .rcx = b := by rw [regs₂]; exact hb
      let m₃ := (((m₂.set .rdx 0#64).flags (some false) (some true)).goto (pos + 12))
      obtain ⟨r₃, h₃⟩ := h₂.scratch hat₂ (m' := m₃)
        (by simp [exec, execAlu, size, m₃]) rfl rfl (fun r _ _ h3 => set_other h3)
      have hbn : b.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hlt : a.toNat / b.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
      let m₄ := (((m₃.set .rax (BitVec.ofNat 64 (a.toNat / b.toNat))).set .rdx
        (BitVec.ofNat 64 (a.toNat % b.toNat))).flags none none).goto (pos + 15)
      obtain ⟨r₄, h₄⟩ := h₃.scratch hat₃ (m' := m₄)
        (by
          have e1 : m₃.regs .rax = a := rax₂
          have e2 : m₃.regs .rcx = b := rcx₂
          have e3 : m₃.regs .rdx = 0#64 := rfl
          simp only [exec, e1, e2, e3, size]
          have : ¬(b.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat / b.toNat) := by omega
          simp [m₄, hbn, hlt])
        rfl rfl (fun r h1 _ h3 => by
          show (Mach.set _ _ _).regs r = _
          rw [set_other h3, set_other h1])
      simp only [hz, ite_false]
      exact ⟨m₄, r₁.trans (r₂.trans (r₃.trans r₄)), hm₂, h₄, rfl, rfl⟩
  have shift : ∀ (i : Instr) (is : List Instr) (f : Word → Nat → Word),
      size i = 3 →
      (∀ (q : Mach) n, exec E i n q =
        some (((q.set .rax (f (q.regs .rax) ((q.regs .rcx).toNat % 64))).flags none none).goto n)) →
      At E pos ([.movImm .rdx 64#64, .alu .cmp .rcx .rdx,
        .jcc .ae (rel (sitePos p .shift (pos + 19)) (pos + 19)), i] ++ is) →
      ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧
        if b.toNat < 64 then Here E K fr t (pos + 22) s m' ∧ m'.regs .rax = f a b.toNat
        else HaltAt E K (.trap .shift) s.fuel m' := by
    intro i is f hs hexec hat
    have hat₁ : At E (pos + 10) _ := hat.tail
    have hat₂ : At E (pos + 13) _ := hat₁.tail
    have hat₃ : At E (pos + 19) _ := hat₂.tail
    obtain ⟨r₁, h₁⟩ := h.scratch hat (m' := (m.set .rdx 64#64).goto (pos + 10)) rfl rfl rfl
      (fun r _ _ h3 => set_other h3)
    let m₂ := (((m.set .rdx 64#64).goto (pos + 10)).flags (some (decide (b.toNat < 64)))
      (some (b - 64#64 == 0#64))).goto (pos + 13)
    obtain ⟨r₂, h₂⟩ := h₁.scratch hat₁ (m' := m₂)
      (by
        have e1 : ((m.set .rdx 64#64).goto (pos + 10)).regs .rcx = b := hb
        have e2 : ((m.set .rdx 64#64).goto (pos + 10)).regs .rdx = 64#64 := rfl
        simp only [exec, execAlu, e1, e2, size]; rfl) rfl rfl (fun _ _ _ _ => rfl)
    obtain ⟨m₃, r₃, hm₃, h₃⟩ := run_guard G h₂ hat₂ rfl (bad := !decide (b.toNat < 64)) rfl
    by_cases hlt : b.toNat < 64
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h₃
      obtain ⟨h₃, regs₃⟩ := h₃
      have rax₃ : m₃.regs .rax = a := by rw [regs₃]; exact ha
      have rcx₃ : m₃.regs .rcx = b := by rw [regs₃]; exact hb
      have hmod : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt hlt
      obtain ⟨r₄, h₄⟩ := h₃.scratch hat₃
        (m' := ((m₃.set .rax (f a b.toNat)).flags none none).goto (pos + 19 + 3))
        (by rw [hexec, rax₃, rcx₃, hmod, hs]; rfl) (by rw [hs]; rfl) rfl
        (fun r h1 _ _ => set_other h1)
      rw [hs] at h₄
      simp only [hlt, ite_true]
      exact ⟨_, r₁.trans (r₂.trans (r₃.trans r₄)), hm₃, h₄, rfl⟩
    · simp only [hlt, decide_false, Bool.not_false, ite_true] at h₃
      simp only [hlt, ite_false]
      exact ⟨m₃, r₁.trans (r₂.trans r₃), hm₃, h₃⟩
  have simple : ∀ (i : Instr) (is : List Instr) (m₁ : Mach) (w : Word), size i = 3 → At E pos (i :: is) →
      exec E i (pos + 3) m = some m₁ → m₁.pc = pos + 3 → m₁.mem = m.mem →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → m₁.regs r = m.regs r) → m₁.regs .rax = w →
      ∃ m', Reach E m m' ∧ m'.mem = m.mem ∧ Here E K fr t (pos + 3) s m' ∧ m'.regs .rax = w := by
    intro i is m₁ w hs hat he hpc hmem hregs hw
    obtain ⟨r₁, h₁⟩ := h.scratch hat (by rw [hs]; exact he) (by rw [hs]; exact hpc) hmem hregs
    rw [hs] at h₁
    exact ⟨m₁, r₁, hmem, h₁, hw⟩
  cases op with
  | add =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := arith _ _
      (((m.set .rax (a + b)).flags (some (decide (2 ^ 64 ≤ a.toNat + b.toNat))) (some (a + b == 0#64))).goto (pos + 3))
      _ _ rfl at_ (by simp only [exec, execAlu, ha, hb]) rfl rfl
      (fun r h1 _ _ => set_other h1) rfl rfl
    refine ⟨m', r, hm, ?_⟩
    by_cases hv : a.toNat + b.toNat < 2 ^ 64
    · have : ¬ 2 ^ 64 ≤ a.toNat + b.toNat := by omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false] at h'
      simp only [BinOp.eval, checked, hv, ite_true]
      refine ⟨h'.1, h'.2.trans ?_⟩
      apply BitVec.eq_of_toNat_eq
      show (a + b).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    · have : 2 ^ 64 ≤ a.toNat + b.toNat := by omega
      simp only [this, decide_true, ite_true] at h'
      simp only [BinOp.eval, checked, hv, ite_false]
      exact h'
  | sub =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := arith _ _
      (((m.set .rax (a - b)).flags (some (decide (a.toNat < b.toNat))) (some (a - b == 0#64))).goto (pos + 3))
      _ _ rfl at_ (by simp only [exec, execAlu, ha, hb]) rfl rfl
      (fun r h1 _ _ => set_other h1) rfl rfl
    refine ⟨m', r, hm, ?_⟩
    by_cases hv : a.toNat < b.toNat
    · simp only [hv, decide_true, ite_true] at h'
      simp only [BinOp.eval, hv, ite_true]
      exact h'
    · simp only [hv, decide_false, Bool.false_eq_true, ite_false] at h'
      simp only [BinOp.eval, hv, ite_false]
      exact h'
  | mul =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := arith _ _
      ((((m.set .rax (BitVec.ofNat 64 (a.toNat * b.toNat))).set .rdx
        (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64))).flags
        (some (decide (2 ^ 64 ≤ a.toNat * b.toNat))) none).goto (pos + 3))
      _ _ rfl at_ (by simp only [exec, ha, hb]) rfl rfl
      (fun r h1 _ h3 => by
        show (Mach.set _ _ _).regs r = _
        rw [set_other h3, set_other h1]) rfl rfl
    refine ⟨m', r, hm, ?_⟩
    by_cases hv : a.toNat * b.toNat < 2 ^ 64
    · have : ¬ 2 ^ 64 ≤ a.toNat * b.toNat := by omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false] at h'
      simp only [BinOp.eval, checked, hv, ite_true]
      exact h'
    · have : 2 ^ 64 ≤ a.toNat * b.toNat := by omega
      simp only [this, decide_true, ite_true] at h'
      simp only [BinOp.eval, checked, hv, ite_false]
      exact h'
  | div =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := divide [] at_
    refine ⟨m', r, hm, ?_⟩
    by_cases hz : b = 0#64
    · simp only [hz, ite_true] at h'
      simp only [BinOp.eval, hz, ite_true]
      exact h'
    · simp only [hz, ite_false] at h'
      simp only [BinOp.eval, hz, ite_false]
      exact ⟨h'.1, h'.2.1⟩
  | rem =>
    simp only [opCode, hF] at at_
    obtain ⟨m₁, r₁, hm₁, h₁⟩ := divide _ at_
    by_cases hz : b = 0#64
    · simp only [hz, ite_true] at h₁
      simp only [BinOp.eval, hz, ite_true]
      exact ⟨m₁, r₁, hm₁, h₁⟩
    · simp only [hz, ite_false] at h₁
      obtain ⟨h₁, _, rdx₁⟩ := h₁
      have hat : At E (pos + 15) [.movRR .rax .rdx] := at_.right
      obtain ⟨r₂, h₂⟩ := h₁.scratch hat (m' := (m₁.set .rax (m₁.regs .rdx)).goto (pos + 18)) rfl rfl rfl
        (fun r h1 _ _ => set_other h1)
      simp only [BinOp.eval, hz, ite_false]
      exact ⟨_, r₁.trans r₂, hm₁, h₂, rdx₁⟩
  | and => exact simple _ _ _ _ rfl at_ rfl rfl rfl (fun r h1 _ _ => set_other h1) (by simp [execAlu, Mach.set, Mach.flags, Mach.goto, ha, hb])
  | or => exact simple _ _ _ _ rfl at_ rfl rfl rfl (fun r h1 _ _ => set_other h1) (by simp [execAlu, Mach.set, Mach.flags, Mach.goto, ha, hb])
  | xor => exact simple _ _ _ _ rfl at_ rfl rfl rfl (fun r h1 _ _ => set_other h1) (by simp [execAlu, Mach.set, Mach.flags, Mach.goto, ha, hb])
  | shl =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := shift .shl [] (fun x n => x <<< n) rfl (fun _ _ => rfl) at_
    refine ⟨m', r, hm, ?_⟩
    by_cases hlt : b.toNat < 64
    · simp only [hlt, ite_true] at h'
      simp only [BinOp.eval, hlt, ite_true]
      exact h'
    · simp only [hlt, ite_false] at h'
      simp only [BinOp.eval, hlt, ite_false]
      exact h'
  | shr =>
    simp only [opCode, hF] at at_
    obtain ⟨m', r, hm, h'⟩ := shift .shr [] (fun x n => x >>> n) rfl (fun _ _ => rfl) at_
    refine ⟨m', r, hm, ?_⟩
    by_cases hlt : b.toNat < 64
    · simp only [hlt, ite_true] at h'
      simp only [BinOp.eval, hlt, ite_true]
      exact h'
    · simp only [hlt, ite_false] at h'
      simp only [BinOp.eval, hlt, ite_false]
      exact h'
  | cmp c =>
    have hat₁ : At E (pos + 3) _ := at_.tail
    have hat₂ : At E (pos + 13) _ := hat₁.tail
    let m₁ := (m.flags (some (decide (a.toNat < b.toNat))) (some (a - b == 0#64))).goto (pos + 3)
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := m₁) (by simp only [exec, execAlu, ha, hb, size]; rfl)
      rfl rfl (fun _ _ _ _ => rfl)
    let m₂ := (m₁.set .rax 0#64).goto (pos + 13)
    obtain ⟨r₂, h₂⟩ := h₁.scratch hat₁ (m' := m₂) rfl rfl rfl (fun r h1 _ _ => set_other h1)
    have hc : c.cond.holds m₂ = some (c.holds a b) := cmp_holds c a b m₂ rfl rfl
    obtain ⟨r₃, h₃⟩ := h₂.scratch hat₂ (m' := (m₂.set .rax (ofBool (c.holds a b))).goto (pos + 16))
      (by
        have e : m₂.regs .rax = 0#64 := rfl
        simp only [exec, hc, Option.map_some, e, setcc_value rfl, size]) rfl rfl
      (fun r h1 _ _ => set_other h1)
    exact ⟨_, r₁.trans (r₂.trans r₃), rfl, h₃, rfl⟩

end

end BloodJit
