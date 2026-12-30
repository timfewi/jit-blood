import BloodJit.Simulation

/-!
# Function activations, loops and the full simulation
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat}

theorem size_zeros (n : Nat) : sizeAll (zeros n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros, sizeAll, size, ih]; omega

/-- Pushing `n` zeros below slot `k`. -/
theorem run_zeros (hs : E.stackBase + 8 * E.slots ≤ 2 ^ 64) :
    ∀ (n k pos : Nat) (m : Mach) (is : List Instr), n ≤ k → k ≤ E.slots → m.regs .rax = 0#64 →
      m.regs .rsp = E.addr k → m.pc = pos → At E pos (zeros n ++ is) →
      ∃ m', Reach E m m' ∧ m'.pc = pos + 2 * n ∧ m'.regs .rsp = E.addr (k - n) ∧
        (∀ r, r ≠ .rsp → m'.regs r = m.regs r) ∧ (∀ j, k - n ≤ j → j < k → m'.mem j = 0#64) ∧
        ∀ j, k ≤ j → m'.mem j = m.mem j := by
  intro n
  induction n with
  | zero =>
    intro k pos m is _ _ _ hr hp _
    exact ⟨m, .refl m, by simpa using hp, hr, fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro k pos m is hn hk hz hr hp at_
    have hr' : m.regs .rsp - 8#64 = E.addr (k - 1) := by rw [hr, addr_pred (by omega)]
    let m₁ := ((m.write (k - 1) (m.regs .rax)).set .rsp (E.addr (k - 1))).goto (pos + 2)
    have r₁ : Reach E m m₁ := .one at_ hp (by
      simp only [exec, hr', slot_addr hs (show k - 1 < E.slots by omega), Option.map_some, size]; rfl)
    obtain ⟨m₂, r₂, pc₂, rsp₂, regs₂, new₂, old₂⟩ := ih (k - 1) (pos + 2) m₁ is (by omega) (by omega) hz rfl rfl
      at_.tail
    refine ⟨m₂, r₁.trans r₂, by omega, by rw [rsp₂]; congr 1; omega, ?_, ?_, ?_⟩
    · intro r hr; rw [regs₂ r hr]; exact set_other hr
    · intro j h1 h2
      by_cases hj : j = k - 1
      · rw [old₂ j (by omega)]
        simp [m₁, Mach.write, Mach.set, Mach.goto, hj, hz]
      · exact new₂ j (by omega) (by omega)
    · intro j h1
      rw [old₂ j (by omega)]
      have : j ≠ k - 1 := by omega
      simp [m₁, Mach.write, Mach.set, Mach.goto, this]

theorem sim_fn {n : Nat} (G : Global E p K) (IH : SimTm E p K n) : SimFn E p K n := by
  intro f fn d ws fuel r s' k m hf hws he htop hroom hpc hrsp hrbx hr14 hr12 hr13 hr15 hargs
  obtain ⟨hAL, hA20, hF20, _⟩ := G.fnFit f fn hf
  have hcode := G.fnAt f fn hf
  have hB := G.block
  have hsmall := G.small
  simp only [Fn.frame] at hroom hF20
  let extra := fn.locals - fn.arity
  let P := fnPos p f
  have at₀ : At E P ([.push .rbp, .movRR .rbp .rsp, .movImm .rax 0#64] ++ (zeros extra ++
      (compile (fn.labels (fnPos p) trapPos P) fn.body extra (P + 15 + 2 * extra)
        (fn.labels (fnPos p) trapPos P).epilogue (fn.labels (fnPos p) trapPos P).epilogue ++
        [.movRR .rsp .rbp, .pop .rbp, .ret]))) := hcode
  have at₁ : At E (P + 2) _ := at₀.tail
  have at₂ : At E (P + 5) _ := at₁.tail
  have at₃ : At E (P + 15) (zeros extra ++ (compile _ _ _ _ _ _ ++ _)) := at₂.tail
  have at₄ := at₃.right
  rw [size_zeros] at at₄
  have at₅ := at₄.right
  rw [size_compile] at at₅
  let ep := P + 15 + 2 * extra + len fn.body
  have at₅ : At E ep [.movRR .rsp .rbp, .pop .rbp, .ret] := at₅
  have hep : ep < 2 ^ 31 := by have := at₅.next; simp only [size] at this; omega
  let fr : Frame := { A := fn.arity, L := fn.locals, b := k - 1, T := extra + need fn.body, ep, d }
  have hk : 1 ≤ k := by omega
  have ok : fr.Ok p K :=
    { arity := hAL, arity20 := hA20, temps20 := by simp only [fr, extra]; omega
      locals := by simp only [fr, extra]; omega
      top := by simp only [fr]; omega
      room := by simp only [fr, extra]; omega
      ep := hep }
  have hr' : m.regs .rsp - 8#64 = E.addr (k - 1) := by rw [hrsp, addr_pred (by omega)]
  let m₁ := ((m.write (k - 1) (m.regs .rbp)).set .rsp (E.addr (k - 1))).goto (P + 2)
  have r₁ : Reach E m m₁ := .one at₀ hpc (by
    simp only [exec, hr', slot_addr G.stack (show k - 1 < E.slots by omega), Option.map_some, size]; rfl)
  let m₂ := (m₁.set .rbp (E.addr (k - 1))).goto (P + 5)
  have r₂ : Reach E m₁ m₂ := .one at₁ rfl rfl
  let m₃ := (m₂.set .rax 0#64).goto (P + 15)
  have r₃ : Reach E m₂ m₃ := .one at₂ rfl rfl
  obtain ⟨m₄, r₄, pc₄, rsp₄, regs₄, new₄, old₄⟩ := run_zeros G.stack extra (k - 1) (P + 15) m₃ _
    (by simp only [extra]; omega) (by omega) rfl rfl rfl at₃
  have mem₃ : ∀ j, j ≠ k - 1 → m₃.mem j = m.mem j := by
    intro j hj; simp [m₃, m₂, m₁, Mach.write, Mach.set, Mach.goto, hj]
  have saved₃ : m₃.mem (k - 1) = m.regs .rbp := by simp [m₃, m₂, m₁, Mach.write, Mach.set, Mach.goto]
  have h₄ : Here E K fr extra (P + 15 + 2 * extra)
      { locals := ws ++ List.replicate (fn.locals - fn.arity) 0#64, fuel := fuel } m₄ := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rsp₄, pc₄⟩
    · rw [regs₄ _ (by decide)]; exact hrbx
    · rw [regs₄ _ (by decide)]; rfl
    · rw [regs₄ _ (by decide)]; exact hr12
    · rw [regs₄ _ (by decide)]; exact hr13
    · rw [regs₄ _ (by decide)]; exact hr14
    · rw [regs₄ _ (by decide)]; exact hr15
    · simp only [List.length_append, List.length_replicate, hws, fr]; omega
    · intro i w hi
      by_cases hia : i < fn.arity
      · have hslot : fr.slot i = k + 1 + (fn.arity - 1 - i) := by
          simp only [Frame.slot, slotIdx, fr, hia, ite_true]; omega
        rw [List.getElem?_append_left (by omega)] at hi
        rw [hslot, old₄ _ (by omega), mem₃ _ (by omega)]
        exact hargs i w hi
      · have hslot : fr.slot i = k - 1 - 1 - (i - fn.arity) := by
          simp only [Frame.slot, slotIdx, fr, hia, ite_false]
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at hi
        split at hi
        · have hw := Option.some.inj hi
          rw [hslot, ← hw]
          exact new₄ _ (by simp only [extra]; omega) (by omega)
        · cases hi
  obtain ⟨m₅, r₅, keep₅, post₅⟩ := IH fr fn.body _ s' r extra (P + 15 + 2 * extra) ep ep m₄ ok he
    (Nat.le_refl _) (Nat.le_refl _) hep hep at₄.left h₄
  have above : ∀ j, k - 1 ≤ j → (∀ i, i < fr.L → j ≠ fr.slot i) → j ≠ k - 1 → m₅.mem j = m.mem j := by
    intro j h1 h2 h3
    rw [keep₅ j (by simp only [fr]; omega) h2, old₄ j h1, mem₃ j h3]
  have slots : ∀ i, i < fr.L → fr.slot i < k - 1 ∨ (k + 1 ≤ fr.slot i ∧ fr.slot i < k + 1 + fn.arity) := by
    intro i hi
    simp only [Frame.slot, slotIdx, fr] at hi ⊢
    split <;> omega
  have upper : ∀ j, k + 1 + fn.arity ≤ j → m₅.mem j = m.mem j :=
    fun j hj => above j (by omega) (fun i hi => by have := slots i hi; omega) (by omega)
  have r₀₅ := r₁.trans (r₂.trans (r₃.trans (r₄.trans r₅)))
  by_cases ht : ∃ tr, r = .trap tr
  · obtain ⟨tr, rfl⟩ := ht
    exact ⟨m₅, r₀₅, upper, post₅⟩
  · have done : m₅.pc = ep ∧ m₅.regs .rax = r.returned ∧ Rel E K fr s' m₅ := by
      cases r with
      | val w => exact ⟨post₅.1.pc, post₅.2, post₅.1.rel⟩
      | trap tr => exact absurd ⟨tr, rfl⟩ ht
      | _ => exact post₅
    have hnt : r.isTrap = none := by cases r <;> simp_all [Res.isTrap]
    obtain ⟨pc₅, rax₅, rel₅⟩ := done
    have savedRbp : m₅.mem (k - 1) = m.regs .rbp := by
      rw [keep₅ (k - 1) (by simp only [fr]; omega) (fun i hi => by have := slots i hi; omega),
        old₄ _ (Nat.le_refl _), saved₃]
    have savedRet : m₅.mem k = m.mem k :=
      above k (by omega) (fun i hi => by have := slots i hi; omega) (by omega)
    have at₆ : At E (ep + 3) _ := at₅.tail
    have at₇ : At E (ep + 5) _ := at₆.tail
    let m₆ := (m₅.set .rsp (E.addr (k - 1))).goto (ep + 3)
    have r₆ : Reach E m₅ m₆ := .one at₅ pc₅ (by simp only [exec, rel₅.rbp, size]; rfl)
    let m₇ := ((m₆.set .rsp (E.addr k)).set .rbp (m.regs .rbp)).goto (ep + 5)
    have r₇ : Reach E m₆ m₇ := .one at₆ rfl (by
      have e1 : m₆.regs .rsp = E.addr (k - 1) := rfl
      have e2 : m₆.mem (k - 1) = m.regs .rbp := savedRbp
      have e3 : k - 1 + 1 = k := by omega
      simp only [exec, e1, slot_addr G.stack (show k - 1 < E.slots by omega), Option.map_some, addr_succ, e2,
        e3, size]; rfl)
    let m₈ := (m₇.set .rsp (E.addr (k + 1))).goto (m.mem k - E.codeBase).toNat
    have r₈ : Reach E m₇ m₈ := .one at₇ rfl (by
      have e1 : m₇.regs .rsp = E.addr k := rfl
      have e2 : m₇.mem k = m.mem k := savedRet
      simp only [exec, e1, slot_addr G.stack (show k < E.slots by omega), Option.map_some, addr_succ, e2]; rfl)
    refine ⟨m₈, r₀₅.trans (r₆.trans (r₇.trans r₈)), upper, ?_⟩
    rw [hnt]
    exact ⟨rfl, rax₅, rfl, rfl, rel₅.rbx, rel₅.r14, rel₅.r12, rel₅.r13, rel₅.r15⟩

theorem word_pred {d : Word} (h : d ≠ 0#64) : (d - 1#64).toNat + 1 = d.toNat := by
  have h0 : d.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  have := d.isLt
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem return_address (base : Word) {n : Nat} (h : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable {fr : Frame}

theorem sim_call {n f : Nat} {args : List Tm} {s s' : St} {r : Res} {t pos kb kc : Nat} {m : Mach}
    (G : Global E p K) (IHa : SimArgs E p K n) (IHf : SimFn E p K n) (ok : fr.Ok p K)
    (he : eval p E.ctx (n + 1) fr.d (.call f args) s = some (r, s')) (hl : fr.L - fr.A ≤ t)
    (hn : t + need (.call f args) ≤ fr.T) (hkb : kb < 2 ^ 31) (hkc : kc < 2 ^ 31)
    (at_ : At E pos (compile (fr.labels p) (.call f args) t pos kb kc)) (h : Here E K fr t pos s m) :
    ∃ m', Reach E m m' ∧ Post E K fr t (pos + len (.call f args)) kb kc r s' m m' := by
  simp only [need] at hn
  simp only [compile] at at_
  simp only [len]
  cases hf : p[f]? with
  | none => simp [eval, hf] at he
  | some fn =>
    by_cases hlen : args.length = fn.arity
    · cases hx : evalArgs p E.ctx n fr.d args s with
      | none => simp [eval, hf, hlen, hx] at he
      | some q =>
        obtain ⟨rx, s₁⟩ := q
        obtain ⟨m₁, r₁, post₁⟩ := IHa fr args s s₁ rx t pos kb kc m ok hx hl hn hkb hkc at_.left h
        cases rx with
        | stop rx =>
          simp only [eval, hf, hlen, hx, ite_true, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨m₁, r₁, post₁.2.abnormal post₁.1 (.refl _ _ _) (Nat.le_refl t)⟩
        | vals ws =>
          simp only [eval, hf, hlen, hx, ite_true] at he
          obtain ⟨len₁, fit₁, keep₁, h₁, vals₁⟩ := post₁
          have a₁ := at_.right
          rw [size_compileArgs] at a₁
          generalize hP : pos + lenArgs args = P at a₁ h₁
          have a₂ : At E (P + 3) _ := a₁.tail
          have a₃ : At E (P + 9) _ := a₂.tail
          have a₄ : At E (P + 12) _ := a₃.tail
          have a₅ : At E (P + 18) _ := a₄.tail
          have a₆ : At E (P + 25) _ := a₅.tail
          have a₇ : At E (P + 32) _ := a₆.tail
          have a₈ : At E (P + 37) _ := a₇.tail
          have a₉ : At E (P + 44) _ := a₈.tail
          obtain ⟨r₂, h₂⟩ := h₁.scratch a₁
            (m' := (m₁.flags (some false) (some (fr.d == 0#64))).goto (P + 3))
            (by simp only [exec, h₁.rel.r14, test_self, size]) rfl rfl (fun _ _ _ _ => rfl)
          obtain ⟨m₃, r₃, mem₃, h₃⟩ := run_guard G h₂ a₂ rfl (bad := (fr.d == 0#64)) rfl
          have keep₃ : Keep fr t m m₃ := keep₁.trans (.of_mem mem₃) (Nat.le_refl t)
          by_cases hd : fr.d = 0#64
          · simp only [hd, ite_true, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            simp only [hd, beq_self_eq_true, ite_true] at h₃
            exact ⟨m₃, r₁.trans (r₂.trans r₃), keep₃, h₃⟩
          · have hd' : (fr.d == 0#64) = false := by simp [hd]
            simp only [hd, ite_false] at he
            simp only [hd', Bool.false_eq_true, ite_false] at h₃
            obtain ⟨h₃, _⟩ := h₃
            obtain ⟨r₄, h₄⟩ := h₃.scratch a₃
              (m' := (m₃.flags (some false) (some (s₁.fuel == 0#64))).goto (P + 12))
              (by simp only [exec, h₃.rel.rbx, test_self, size]) rfl rfl (fun _ _ _ _ => rfl)
            obtain ⟨m₅, r₅, mem₅, h₅⟩ := run_guard G h₄ a₄ rfl (bad := (s₁.fuel == 0#64)) rfl
            have keep₅ : Keep fr t m m₅ := keep₃.trans (.of_mem mem₅) (Nat.le_refl t)
            by_cases hq : s₁.fuel = 0#64
            · simp only [hq, ite_true, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              simp only [hq, beq_self_eq_true, ite_true] at h₅
              exact ⟨m₅, r₁.trans (r₂.trans (r₃.trans (r₄.trans r₅))), keep₅, by rw [← hq] at h₅; exact h₅⟩
            · have hq' : (s₁.fuel == 0#64) = false := by simp [hq]
              simp only [hq, ite_false] at he
              simp only [hq', Bool.false_eq_true, ite_false] at h₅
              obtain ⟨h₅, _⟩ := h₅
              obtain ⟨hAL, hA20, hF20, hFle⟩ := G.fnFit f fn hf
              have hroom := ok.room
              have hT := ok.temp_le
              have hK := ok.top
              have hB := G.block
              have hsmall := G.small
              have hdn := word_pred hd
              have hmul : p.frame * fr.d.toNat = p.frame * (fr.d - 1#64).toNat + p.frame := by
                rw [← hdn, Nat.mul_succ]
              have hfr2 : 2 ≤ fn.frame := by simp only [Fn.frame]; omega
              have one32 : (1#32).signExtend 64 = 1#64 := by decide
              let b' := fr.b - (t + args.length)
              let m₆ := ((m₅.set .r14 (fr.d - 1#64)).flags
                (some (decide (fr.d.toNat < (1#64).toNat))) (some (fr.d - 1#64 == 0#64))).goto (P + 25)
              have r₆ : Reach E m₅ m₆ := .one a₅ h₅.pc (by simp only [exec, h₅.rel.r14, one32, size]; rfl)
              let m₇ := ((m₆.set .rbx (s₁.fuel - 1#64)).flags
                (some (decide (s₁.fuel.toNat < (1#64).toNat))) (some (s₁.fuel - 1#64 == 0#64))).goto (P + 32)
              have r₇ : Reach E m₆ m₇ := .one a₆ rfl (by
                have e : m₆.regs .rbx = s₁.fuel := h₅.rel.rbx
                simp only [exec, e, one32, size]; rfl)
              have hfb : fnPos p f < 2 ^ 31 := by
                have := (G.fnAt f fn hf).next (i := .push .rbp); omega
              have hrsp : m₇.regs .rsp - 8#64 = E.addr (b' - 1) := by
                have e : m₇.regs .rsp = E.addr b' := h₅.rsp
                rw [e, addr_pred (by simp only [b']; omega)]
              have hnext := a₇.next
              simp only [size] at hnext
              let ret := E.codeBase + BitVec.ofNat 64 (P + 37)
              let m₈ := ((m₇.write (b' - 1) ret).set .rsp (E.addr (b' - 1))).goto (fnPos p f)
              have r₈ : Reach E m₇ m₈ := .one a₇ rfl (by
                simp only [exec, hrsp, slot_addr G.stack (show b' - 1 < E.slots by simp only [b']; omega), size,
                  Option.bind_some, Frame.labels, branch_rel hfb (show P + 37 < 2 ^ 31 by omega),
                  Option.map_some]; rfl)
              have mem₈ : ∀ j, j ≠ b' - 1 → m₈.mem j = m₁.mem j := by
                intro j hj
                have e : m₅.mem j = m₁.mem j := by rw [mem₅]; exact congrFun mem₃ j
                simp only [m₈, m₇, m₆, Mach.write, Mach.set, Mach.goto, Mach.flags, hj, ite_false, e]
              cases hy : eval p E.ctx n (fr.d - 1#64) fn.body
                  { locals := ws ++ List.replicate (fn.locals - fn.arity) 0#64, fuel := s₁.fuel - 1#64 } with
              | none => simp [hy] at he
              | some q =>
                obtain ⟨ry, s₂⟩ := q
                obtain ⟨m₉, r₉, upper₉, post₉⟩ := IHf f fn (fr.d - 1#64) ws (s₁.fuel - 1#64) ry s₂ (b' - 1) m₈
                  hf (by omega) hy (by simp only [b']; omega) (by simp only [b']; omega)
                  rfl rfl rfl rfl h₅.rel.r12 h₅.rel.r13 h₅.rel.r15
                  (by
                    intro i w hw
                    have hi := (List.getElem?_eq_some_iff.mp hw).1
                    have e : b' - 1 + 1 + (fn.arity - 1 - i) = fr.b - (t + 1 + i) := by simp only [b']; omega
                    rw [e, mem₈ _ (by simp only [b']; omega)]
                    exact vals₁ i w hw)
                have reach := r₁.trans (r₂.trans (r₃.trans (r₄.trans (r₅.trans (r₆.trans (r₇.trans
                  (r₈.trans r₉)))))))
                have above : ∀ j, fr.b - t ≤ j → m₉.mem j = m₁.mem j := by
                  intro j hj
                  rw [upper₉ j (by simp only [b']; omega), mem₈ j (by simp only [b']; omega)]
                have keep₉ : Keep fr t m m₉ := fun j h1 h2 => by rw [above j h1, keep₁ j h1 h2]
                cases ht : ry.isTrap with
                | some tr =>
                  have hry : ry = .trap tr := by cases ry <;> simp_all [Res.isTrap]
                  subst hry
                  simp only [hy, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  exact ⟨m₉, reach, keep₉, post₉⟩
                | none =>
                  rw [ht] at post₉
                  obtain ⟨pc₉, rax₉, _, rbp₉, rbx₉, r14₉, r12₉, r13₉, r15₉⟩ := post₉
                  have hres : r = .val ry.returned ∧ s' = { s₁ with fuel := s₂.fuel } := by
                    cases ry <;> simp_all [Res.returned, Res.isTrap]
                  obtain ⟨rfl, rfl⟩ := hres
                  have hret : m₈.mem (b' - 1) = ret := by simp [m₈, Mach.write, Mach.set, Mach.goto]
                  rw [hret, return_address E.codeBase (by omega)] at pc₉
                  let m₁₀ := ((m₉.set .r14 fr.d).flags
                    (some (decide (2 ^ 64 ≤ (fr.d - 1#64).toNat + (1#64).toNat)))
                    (some (fr.d == 0#64))).goto (P + 44)
                  have r₁₀ : Reach E m₉ m₁₀ := .one a₈ pc₉ (by
                    have e : fr.d - 1#64 + 1#64 = fr.d := BitVec.sub_add_cancel _ _
                    simp only [exec, r14₉, one32, e, size]; rfl)
                  have rel₁₀ : Rel E K fr { s₁ with fuel := s₂.fuel } m₁₀ :=
                    { rbx := rbx₉
                      rbp := by
                        show m₉.regs .rbp = _
                        rw [rbp₉]; exact h₅.rel.rbp
                      r12 := r12₉, r13 := r13₉, r14 := rfl, r15 := r15₉
                      len := h₁.rel.len
                      slots := fun i w hi => by
                        have hi' : i < fr.L := by rw [← h₁.rel.len]; exact (List.getElem?_eq_some_iff.mp hi).1
                        show m₉.mem _ = w
                        rw [above _ (ok.slot_ge hi' hl)]
                        exact h₁.rel.slots i w hi }
                  obtain ⟨m₁₁, r₁₁, h₁₁, mem₁₁, rax₁₁⟩ := run_lea ok rel₁₀ rfl (by omega) a₉
                  refine ⟨m₁₁, reach.trans (r₁₀.trans r₁₁), keep₉.trans (.of_mem mem₁₁) (Nat.le_refl t), ?_, ?_⟩
                  · have e : pos + (lenArgs args + 51) = P + 44 + 7 := by omega
                    rw [e]; exact h₁₁
                  · rw [rax₁₁]; exact rax₉
    · simp [eval, hf, hlen] at he

/-! ## Loops -/

theorem sim_loop {n : Nat} (G : Global E p K) (IH : SimTm E p K n) (IHc : SimCnd E p K n)
    (IHl : SimLoop E p K n) : SimLoop E p K (n + 1) := by
  intro fr c b s s' r t pos kb kc m ok he hl hn at_ hrel hpc
  have at0 := at_
  simp only [need] at hn
  simp only [compile] at at_
  have hsmall := G.small
  have a₁ : At E (pos + 7) _ := at_.tail
  have a₂ : At E (pos + 10) _ := a₁.tail
  have a₃ : At E (pos + 16) _ := a₂.tail
  have a₄ : At E (pos + 23) (compileCnd _ _ _ _ _ _ _ ++ (compile _ _ _ _ _ _ ++ _)) := a₃.tail
  have a₅ := a₄.right
  rw [size_compileCnd] at a₅
  have a₆ := a₅.right
  rw [size_compile] at a₆
  generalize hB : pos + 23 + lenCnd c = B at a₄ a₅ a₆
  have a₇ : At E (B + len b + 5) _ := a₆.tail
  have a₈ : At E (B + len b + 12) _ := a₇.tail
  have hexit := a₇.next
  simp only [size] at hexit
  have hpos : pos < 2 ^ 31 := by omega
  have hexit' : B + len b + 5 < 2 ^ 31 := by omega
  have hend : pos + len (.loop c b) = B + len b + 5 + 7 + 10 := by simp only [len]; omega
  obtain ⟨m₁, r₁, h₁, mem₁, _⟩ := run_lea ok hrel hpc (by omega) at_
  obtain ⟨r₂, h₂⟩ := h₁.scratch a₁
    (m' := (m₁.flags (some false) (some (s.fuel == 0#64))).goto (pos + 10))
    (by simp only [exec, h₁.rel.rbx, test_self, size]) rfl rfl (fun _ _ _ _ => rfl)
  obtain ⟨m₃, r₃, mem₃, h₃⟩ := run_guard G h₂ a₂ rfl (bad := (s.fuel == 0#64)) rfl
  have keep₃ : Keep fr t m m₃ := .of_mem (by rw [mem₃]; exact mem₁)
  have reach₃ := r₁.trans (r₂.trans r₃)
  by_cases hq : s.fuel = 0#64
  · simp only [eval, hq, ite_true, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [hq, beq_self_eq_true, ite_true] at h₃
    exact ⟨m₃, reach₃, keep₃, by rw [← hq] at h₃; exact h₃⟩
  · have hq' : (s.fuel == 0#64) = false := by simp [hq]
    simp only [eval, hq, ite_false] at he
    simp only [hq', Bool.false_eq_true, ite_false] at h₃
    obtain ⟨h₃, _⟩ := h₃
    have one32 : (1#32).signExtend 64 = 1#64 := by decide
    let s₀ : St := { s with fuel := s.fuel - 1#64 }
    let m₄ := ((m₃.set .rbx (s.fuel - 1#64)).flags
      (some (decide (s.fuel.toNat < (1#64).toNat))) (some (s.fuel - 1#64 == 0#64))).goto (pos + 23)
    have r₄ : Reach E m₃ m₄ := .one a₃ h₃.pc (by simp only [exec, h₃.rel.rbx, one32, size]; rfl)
    have h₄ : Here E K fr t (pos + 23) s₀ m₄ :=
      ⟨⟨rfl, h₃.rel.rbp, h₃.rel.r12, h₃.rel.r13, h₃.rel.r14, h₃.rel.r15, h₃.rel.len, h₃.rel.slots⟩, h₃.rsp, rfl⟩
    have keep₄ : Keep fr t m m₄ := keep₃.trans (.of_mem rfl) (Nat.le_refl t)
    have reach₄ := reach₃.trans r₄
    have leave : ∀ (s₁ : St) (m₅ : Mach), Rel E K fr s₁ m₅ → m₅.pc = B + len b + 5 → Keep fr t m m₅ →
        Reach E m m₅ → ∃ m', Reach E m m' ∧
          Post E K fr t (pos + len (.loop c b)) kb kc (.val 0#64) s₁ m m' := by
      intro s₁ m₅ rel₅ pc₅ keep₅ reach₅
      obtain ⟨m₆, r₆, h₆, mem₆, _⟩ := run_lea ok rel₅ pc₅ (by omega) a₇
      obtain ⟨r₇, h₇⟩ := h₆.scratch a₈ (m' := (m₆.set .rax 0#64).goto (B + len b + 5 + 7 + 10)) rfl rfl rfl
        (fun r h1 _ _ => set_other h1)
      exact ⟨_, reach₅.trans (r₆.trans r₇), keep₅.trans (.of_mem mem₆) (Nat.le_refl t), by rw [hend]; exact h₇, rfl⟩
    have again : ∀ (s₁ : St) (m₅ : Mach), eval p E.ctx n fr.d (.loop c b) s₁ = some (r, s') →
        Rel E K fr s₁ m₅ → m₅.pc = pos → Keep fr t m m₅ → Reach E m m₅ →
        ∃ m', Reach E m m' ∧ Post E K fr t (pos + len (.loop c b)) kb kc r s' m m' := by
      intro s₁ m₅ he₅ rel₅ pc₅ keep₅ reach₅
      obtain ⟨m₆, r₆, post₆⟩ := IHl fr c b s₁ s' r t pos kb kc m₅ ok he₅ hl (by simp only [need]; omega)
        at0 rel₅ pc₅
      exact ⟨m₆, reach₅.trans r₆, post₆.before keep₅⟩
    cases hx : evalCnd p E.ctx n fr.d c s₀ with
    | none => simp [s₀, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₅, r₅, post₅⟩ := IHc fr c s₀ s₁ rx t (pos + 23) (B + len b + 5) pos (B + len b + 5) m₄ ok hx hl
        (by omega) hexit' hpos hexit' a₄.left h₄
      have reach₅ := reach₄.trans r₅
      cases rx with
      | holds v =>
        cases v with
        | false =>
          simp only [s₀] at hx
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨keep₅, h₅⟩ := post₅
          simp only [Bool.false_eq_true, ite_false] at h₅
          exact leave _ m₅ h₅.rel h₅.pc (keep₄.trans keep₅ (Nat.le_refl t)) reach₅
        | true =>
          simp only [s₀] at hx
          simp only [hx] at he
          obtain ⟨keep₅, h₅⟩ := post₅
          simp only [ite_true, hB] at h₅
          have keep₅ := keep₄.trans keep₅ (Nat.le_refl t)
          cases hy : eval p E.ctx n fr.d b s₁ with
          | none => simp [hy] at he
          | some q =>
            obtain ⟨ry, s₂⟩ := q
            obtain ⟨m₆, r₆, post₆⟩ := IH fr b s₁ s₂ ry t B (B + len b + 5) pos m₅ ok hy hl (by omega) hexit'
              hpos a₅.left h₅
            have reach₆ := reach₅.trans r₆
            have keep₆ := keep₅.trans post₆.1 (Nat.le_refl t)
            cases ry with
            | val w =>
              simp only [hy] at he
              have h₆ := post₆.2.1
              have r₇ := jmp_to a₆ G.small rfl h₆.pc hpos
              exact again s₂ _ he (h₆.goto (pos' := pos)).rel rfl (keep₆.trans (.of_mem rfl) (Nat.le_refl t))
                (reach₆.trans r₇)
            | cont =>
              simp only [hy] at he
              exact again s₂ m₆ he post₆.2.2.2 post₆.2.1 keep₆ reach₆
            | brk =>
              simp only [hy, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact leave _ m₆ post₆.2.2.2 post₆.2.1 keep₆ reach₆
            | ret w =>
              simp only [hy, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨m₆, reach₆, keep₆, post₆.2⟩
            | trap tr =>
              simp only [hy, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨m₆, reach₆, keep₆, post₆.2⟩
      | stop rx =>
        simp only [s₀] at hx
        obtain ⟨hv, keep₅, post₅⟩ := post₅
        have keep₅ := keep₄.trans keep₅ (Nat.le_refl t)
        cases rx with
        | val w => exact absurd rfl (hv w)
        | cont =>
          simp only [hx] at he
          exact again s₁ m₅ he post₅.2.2 post₅.1 keep₅ reach₅
        | brk =>
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact leave _ m₅ post₅.2.2 post₅.1 keep₅ reach₅
        | ret w =>
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨m₅, reach₅, keep₅, post₅⟩
        | trap tr =>
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨m₅, reach₅, keep₅, post₅⟩

/-! ## Terms -/

theorem sim_tm {n : Nat} (G : Global E p K) (IH : SimTm E p K n) (IHc : SimCnd E p K n)
    (IHa : SimArgs E p K n) (IHl : SimLoop E p K (n + 1)) : SimTm E p K (n + 1) := by
  intro fr tm s s' r t pos kb kc m ok he hl hn hkb hkc at_ h
  have hsmall := G.small
  have hB := G.block
  cases tm with
  | lit w =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rax w).goto (pos + 10)) rfl rfl rfl
      (fun r h1 _ _ => set_other h1)
    exact ⟨_, r₁, .of_mem rfl, h₁, rfl⟩
  | var i =>
    simp only [eval, Option.map_eq_some_iff, Prod.mk.injEq] at he
    obtain ⟨w, hw, rfl, rfl⟩ := he
    have hi : i < fr.L := by rw [← h.rel.len]; exact (List.getElem?_eq_some_iff.mp hw).1
    have hs := ok.slot_lt i
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rax w).goto (pos + 7))
      (by simp only [exec, Base.reg, h.rel.rbp, Frame.labels, ok.slot_addr hi,
            slot_addr G.stack (show fr.slot i < E.slots by omega), Option.map_some,
            h.rel.slots i w hw, size]) rfl rfl (fun r h1 _ _ => set_other h1)
    exact ⟨_, r₁, .of_mem rfl, h₁, rfl⟩
  | ctxLen =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rax (m.regs .r13)).goto (pos + 3)) rfl rfl rfl
      (fun r h1 _ _ => set_other h1)
    exact ⟨_, r₁, .of_mem rfl, h₁, h.rel.r13⟩
  | brk =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rax 0#64).goto (pos + 10)) rfl rfl rfl
      (fun r h1 _ _ => set_other h1)
    have r₂ := jmp_to (m := (m.set .rax 0#64).goto (pos + 10)) (at_.tail : At E (pos + 10) _) G.small rfl rfl hkb
    exact ⟨_, r₁.trans r₂, .of_mem rfl, rfl, rfl, (h₁.goto (pos' := kb)).rel⟩
  | cont =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rax 0#64).goto (pos + 10)) rfl rfl rfl
      (fun r h1 _ _ => set_other h1)
    have r₂ := jmp_to (m := (m.set .rax 0#64).goto (pos + 10)) (at_.tail : At E (pos + 10) _) G.small rfl rfl hkc
    exact ⟨_, r₁.trans r₂, .of_mem rfl, rfl, rfl, (h₁.goto (pos' := kc)).rel⟩
  | ctxAt e =>
    simp only [need] at hn
    simp only [compile] at at_
    cases hx : eval p E.ctx n fr.d e s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr e s s₁ rx t pos kb kc m ok hx hl hn hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨w, rfl⟩ := hv
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have a₁ := at_.right
        rw [size_compile] at a₁
        have a₂ : At E (pos + len e + 3) _ := a₁.tail
        have a₃ : At E (pos + len e + 9) _ := a₂.tail
        have hc := G.ctxFit
        have hlen : (BitVec.ofNat 64 E.ctx.length).toNat = E.ctx.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        let m₂ := (m₁.flags (some (decide (w.toNat < E.ctx.length)))
          (some (w - BitVec.ofNat 64 E.ctx.length == 0#64))).goto (pos + len e + 3)
        obtain ⟨r₂, h₂⟩ := h₁.scratch a₁ (m' := m₂)
          (by simp only [exec, execAlu, rax₁, h₁.rel.r13, hlen, size]; rfl) rfl rfl (fun _ _ _ _ => rfl)
        obtain ⟨m₃, r₃, mem₃, h₃⟩ := run_guard (pos := pos + len e + 3) (next := pos + len e + 9) (tr := .bounds) G h₂ a₂ (by omega)
          (bad := !decide (w.toNat < E.ctx.length)) rfl
        have keep₃ : Keep fr t m m₃ := keep₁.trans (.of_mem mem₃) (Nat.le_refl t)
        simp only [eval, hx] at he
        by_cases hw : w.toNat < E.ctx.length
        · rw [List.getElem?_eq_getElem hw] at he
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h₃
          obtain ⟨h₃, regs₃⟩ := h₃
          have rax₃ : m₃.regs .rax = w := by rw [regs₃]; exact rax₁
          have haddr : (E.ctxBase + w).toNat = E.ctxBase.toNat + w.toNat := by
            rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          have hbyte : E.ctxByte? (E.ctxBase + w) = some (E.ctx[w.toNat]) := by
            simp only [Env.ctxByte?, haddr, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
            exact List.getElem?_eq_getElem hw
          obtain ⟨r₄, h₄⟩ := h₃.scratch a₃
            (m' := (m₃.set .rax ((E.ctx[w.toNat]).setWidth 64)).goto (pos + len e + 14))
            (by simp only [exec, h₃.rel.r12, rax₃, hbyte, Option.map_some, size]) rfl rfl
            (fun r h1 _ _ => set_other h1)
          refine ⟨_, r₁.trans (r₂.trans (r₃.trans r₄)), keep₃.trans (.of_mem rfl) (Nat.le_refl t), ?_, rfl⟩
          simp only [len, ← Nat.add_assoc]; exact h₄
        · rw [List.getElem?_eq_none (by omega)] at he
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [hw, decide_false, Bool.not_false, ite_true] at h₃
          exact ⟨m₃, r₁.trans (r₂.trans r₃), keep₃, h₃⟩
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = rx ∧ s' = s₁ := by cases rx <;> simp_all [eval]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.abnormal hv (.refl _ _ _) (Nat.le_refl t)⟩
  | bin op x y =>
    simp only [need] at hn
    simp only [compile] at at_
    cases hx : eval p E.ctx n fr.d x s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr x s s₁ rx t pos kb kc m ok hx hl (by omega) hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨a, rfl⟩ := hv
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have a₁ := at_.right
        rw [size_compile] at a₁
        cases hy : eval p E.ctx n fr.d y s₁ with
        | none => simp [eval, hx, hy] at he
        | some q =>
          obtain ⟨ry, s₂⟩ := q
          obtain ⟨m₂, r₂, post₂⟩ := sim_right G IH ok hy hl (by omega) hkb hkc a₁ h₁ rax₁
          rcases post₂ with ⟨b, rfl, h₂, rax₂, rcx₂, keep₂⟩ | ⟨hv, post₂⟩
          · have a₂ := a₁.right
            rw [size_rightCode, size_compile] at a₂
            obtain ⟨m₃, r₃, mem₃, post₃⟩ := sim_op G rfl op a₂ h₂
            rw [rax₂, rcx₂] at post₃
            have keep₃ : Keep fr t m m₃ :=
              (keep₁.trans keep₂ (Nat.le_refl t)).trans (.of_mem mem₃) (Nat.le_refl t)
            simp only [eval, hx, hy] at he
            cases ho : op.eval a b with
            | ok w =>
              simp only [ho, Option.some.injEq, Prod.mk.injEq] at he post₃
              obtain ⟨rfl, rfl⟩ := he
              refine ⟨m₃, r₁.trans (r₂.trans r₃), keep₃, ?_, post₃.2⟩
              simp only [len, ← Nat.add_assoc]; exact post₃.1
            | error tr =>
              simp only [ho, Option.some.injEq, Prod.mk.injEq] at he post₃
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨m₃, r₁.trans (r₂.trans r₃), keep₃, post₃⟩
          · have he : r = ry ∧ s' = s₂ := by cases ry <;> simp_all [eval]
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨m₂, r₁.trans r₂, post₂.abnormal hv keep₁ (Nat.le_refl t)⟩
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = rx ∧ s' = s₁ := by cases rx <;> simp_all [eval]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.abnormal hv (.refl _ _ _) (Nat.le_refl t)⟩
  | set i e =>
    simp only [need] at hn
    simp only [compile] at at_
    cases hx : eval p E.ctx n fr.d e s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr e s s₁ rx t pos kb kc m ok hx hl hn hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨w, rfl⟩ := hv
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        simp only [eval, hx] at he
        split at he
        · rename_i hi
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [h₁.rel.len] at hi
          have a₁ := at_.right
          rw [size_compile] at a₁
          have hs := ok.slot_lt i
          let m₂ := (m₁.write (fr.slot i) w).goto (pos + len e + 7)
          have r₂ : Reach E m₁ m₂ := .one a₁ h₁.pc (by
            simp only [exec, Base.reg, h₁.rel.rbp, Frame.labels, ok.slot_addr hi,
              slot_addr G.stack (show fr.slot i < E.slots by omega), Option.map_some, rax₁, size]; rfl)
          refine ⟨m₂, r₁.trans r₂, ?_, ⟨⟨h₁.rel.rbx, h₁.rel.rbp, h₁.rel.r12, h₁.rel.r13, h₁.rel.r14, h₁.rel.r15,
            by simp only [List.length_set]; exact h₁.rel.len, ?_⟩, h₁.rsp, by simp only [len, ← Nat.add_assoc]; rfl⟩, rax₁⟩
          · refine keep₁.trans (t' := t) (fun k _ hk => ?_) (Nat.le_refl t)
            simp [m₂, Mach.write, Mach.goto, hk i hi]
          · intro j v hj
            simp only [List.getElem?_set] at hj
            split at hj
            · subst_vars
              split at hj
              · have := Option.some.inj hj
                simp [m₂, Mach.write, Mach.goto, this]
              · cases hj
            · rename_i hij
              have hj' : j < fr.L := by rw [← h₁.rel.len]; exact (List.getElem?_eq_some_iff.mp hj).1
              have hne : fr.slot j ≠ fr.slot i := fun e => hij (ok.slot_inj hj' hi e).symm
              simp only [m₂, Mach.write, Mach.goto, hne, ite_false]
              exact h₁.rel.slots j v hj
        · cases he
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = rx ∧ s' = s₁ := by
          cases rx with
          | val w => exact absurd rfl (hv w)
          | _ => simp_all [eval]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.abnormal hv (.refl _ _ _) (Nat.le_refl t)⟩
  | seq x y =>
    simp only [need] at hn
    simp only [compile] at at_
    cases hx : eval p E.ctx n fr.d x s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr x s s₁ rx t pos kb kc m ok hx hl (by omega) hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨w, rfl⟩ := hv
        simp only [eval, hx] at he
        have a₁ := at_.right
        rw [size_compile] at a₁
        obtain ⟨m₂, r₂, post₂⟩ := IH fr y s₁ s' r t (pos + len x) kb kc m₁ ok he hl (by omega) hkb hkc a₁
          post₁.2.1
        refine ⟨m₂, r₁.trans r₂, ?_⟩
        simp only [len, ← Nat.add_assoc]
        exact post₂.before post₁.1
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = rx ∧ s' = s₁ := by cases rx <;> simp_all [eval]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.abnormal hv (.refl _ _ _) (Nat.le_refl t)⟩
  | ite c x y =>
    simp only [need] at hn
    simp only [compile] at at_
    have a₁ := at_.right
    rw [size_compileCnd] at a₁
    have a₂ := a₁.right
    rw [size_compile] at a₂
    have a₃ : At E (pos + lenCnd c + len x + 5) _ := a₂.tail
    have hj := a₂.next
    simp only [size] at hj
    have hend : pos + lenCnd c + len x + 5 + len y < 2 ^ 31 := by
      by_cases h0 : len y = 0
      · omega
      · have := a₃.bound (by rw [size_compile]; omega)
        rw [size_compile] at this; omega
    have hlen : pos + len (.ite c x y) = pos + lenCnd c + len x + 5 + len y := by simp only [len]; omega
    cases hx : evalCnd p E.ctx n fr.d c s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IHc fr c s s₁ rx t pos kb kc (pos + lenCnd c + len x + 5) m ok hx hl (by omega)
        hkb hkc (by omega) at_.left h
      cases rx with
      | stop rx =>
        simp only [eval, hx, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.2.abnormal post₁.1 (.refl _ _ _) (Nat.le_refl t)⟩
      | holds v =>
        obtain ⟨keep₁, h₁⟩ := post₁
        cases v with
        | true =>
          simp only [eval, hx] at he
          simp only [ite_true] at h₁
          obtain ⟨m₂, r₂, post₂⟩ := IH fr x s₁ s' r t (pos + lenCnd c) kb kc m₁ ok he hl (by omega) hkb hkc
            a₁.left h₁
          by_cases hv : ∃ w, r = .val w
          · obtain ⟨w, rfl⟩ := hv
            obtain ⟨keep₂, h₂, rax₂⟩ := post₂
            have r₃ := jmp_to a₂ G.small rfl h₂.pc hend
            refine ⟨_, r₁.trans (r₂.trans r₃),
              (keep₁.trans keep₂ (Nat.le_refl t)).trans (.of_mem rfl) (Nat.le_refl t), ?_, rax₂⟩
            rw [hlen]; exact h₂.goto
          · have hv : ∀ w, r ≠ .val w := fun w hw => hv ⟨w, hw⟩
            exact ⟨m₂, r₁.trans r₂, post₂.abnormal hv keep₁ (Nat.le_refl t)⟩
        | false =>
          simp only [eval, hx] at he
          simp only [Bool.false_eq_true, ite_false] at h₁
          obtain ⟨m₂, r₂, post₂⟩ := IH fr y s₁ s' r t _ kb kc m₁ ok he hl (by omega) hkb hkc a₃ h₁
          refine ⟨m₂, r₁.trans r₂, ?_⟩
          rw [hlen]; exact post₂.before keep₁
  | loop c b => exact IHl fr c b s s' r t pos kb kc m ok he hl hn at_ h.rel h.pc
  | ret e =>
    simp only [need] at hn
    simp only [compile] at at_
    cases hx : eval p E.ctx n fr.d e s with
    | none => simp [eval, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr e s s₁ rx t pos kb kc m ok hx hl hn hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨w, rfl⟩ := hv
        simp only [eval, hx, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have a₁ := at_.right
        rw [size_compile] at a₁
        have r₂ := jmp_to a₁ G.small rfl h₁.pc ok.ep
        exact ⟨_, r₁.trans r₂, keep₁.trans (.of_mem rfl) (Nat.le_refl t), rfl, rax₁, (h₁.goto (pos' := fr.ep)).rel⟩
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = rx ∧ s' = s₁ := by cases rx <;> simp_all [eval]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁.abnormal hv (.refl _ _ _) (Nat.le_refl t)⟩
  | call f args => exact sim_call G IHa (sim_fn G IH) ok he hl hn hkb hkc at_ h

theorem simulation (G : Global E p K) (n : Nat) :
    SimTm E p K n ∧ SimCnd E p K n ∧ SimArgs E p K n ∧ SimLoop E p K n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fr tm s s' r t pos kb kc m _ he; simp [eval] at he
    · intro fr c s s' r t pos kb kc no m _ he; simp [evalCnd] at he
    · intro fr args s s' r t pos kb kc m _ he; simp [evalArgs] at he
    · intro fr c b s s' r t pos kb kc m _ he; simp [eval] at he
  | succ n ih =>
    obtain ⟨tm, cnd, args, loop⟩ := ih
    have loop' := sim_loop G tm cnd loop
    exact ⟨sim_tm G tm cnd args loop', sim_cnd G tm cnd, sim_args G tm args, loop'⟩

end

end BloodJit
