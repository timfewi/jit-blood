import BloodJit.Wrapper

/-!
# Forward simulation

Every interpreter result is reproduced by the machine code. The proof is an
induction on the interpreter's step index.
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat}

/-! ## Statements -/

def SimTm (E : Env) (p : Prog) (K n : Nat) : Prop :=
  ∀ (fr : Frame) (tm : Tm) (s s' : St) (r : Res) (t pos kb kc : Nat) (m : Mach), fr.Ok p K →
    eval p E.ctx n fr.d tm s = some (r, s') → fr.L - fr.A ≤ t → t + need tm ≤ fr.T →
    kb < 2 ^ 31 → kc < 2 ^ 31 → At E pos (compile (fr.labels p) tm t pos kb kc) →
    Here E K fr t pos s m →
    ∃ m', Reach E m m' ∧ Post E K fr t (pos + len tm) kb kc r s' m m'

/-- A loop restores `rsp` itself, so `continue` may re-enter it with leftover temporaries. -/
def SimLoop (E : Env) (p : Prog) (K n : Nat) : Prop :=
  ∀ (fr : Frame) (c : Cnd) (b : Tm) (s s' : St) (r : Res) (t pos kb kc : Nat) (m : Mach), fr.Ok p K →
    eval p E.ctx n fr.d (.loop c b) s = some (r, s') → fr.L - fr.A ≤ t →
    t + need (.loop c b) ≤ fr.T → At E pos (compile (fr.labels p) (.loop c b) t pos kb kc) →
    Rel E K fr s m → m.pc = pos →
    ∃ m', Reach E m m' ∧ Post E K fr t (pos + len (.loop c b)) kb kc r s' m m'

def SimArgs (E : Env) (p : Prog) (K n : Nat) : Prop :=
  ∀ (fr : Frame) (args : List Tm) (s s' : St) (r : ArgRes) (t pos kb kc : Nat) (m : Mach),
    fr.Ok p K → evalArgs p E.ctx n fr.d args s = some (r, s') → fr.L - fr.A ≤ t →
    t + needArgs args ≤ fr.T → kb < 2 ^ 31 → kc < 2 ^ 31 →
    At E pos (compileArgs (fr.labels p) args t pos kb kc) → Here E K fr t pos s m →
    ∃ m', Reach E m m' ∧
      match r with
      | .vals ws => ws.length = args.length ∧ t + args.length ≤ fr.T ∧ Keep K fr t m m' ∧
          Here E K fr (t + args.length) (pos + lenArgs args) s' m' ∧
          ∀ i w, ws[i]? = some w → m'.mem (fr.b - (t + 1 + i)) = w
      | .stop r => (∀ w, r ≠ .val w) ∧ Post E K fr t pos kb kc r s' m m'

def SimCnd (E : Env) (p : Prog) (K n : Nat) : Prop :=
  ∀ (fr : Frame) (c : Cnd) (s s' : St) (r : CndRes) (t pos kb kc no : Nat) (m : Mach), fr.Ok p K →
    evalCnd p E.ctx n fr.d c s = some (r, s') → fr.L - fr.A ≤ t → t + needCnd c ≤ fr.T →
    kb < 2 ^ 31 → kc < 2 ^ 31 → no < 2 ^ 31 →
    At E pos (compileCnd (fr.labels p) c t pos kb kc no) → Here E K fr t pos s m →
    ∃ m', Reach E m m' ∧
      match r with
      | .holds v => Keep K fr t m m' ∧ Here E K fr t (if v then pos + lenCnd c else no) s' m'
      | .stop r => (∀ w, r ≠ .val w) ∧ Post E K fr t pos kb kc r s' m m'

/-- The value a function returns for a result of its body. -/
def Res.returned : Res → Word
  | .val w | .ret w => w
  | _ => 0#64

def Res.halted : Res → Option Halt
  | .halt h => some h
  | _ => none

/-- A call with the return address in slot `k` and the arguments above it. -/
def SimFn (E : Env) (p : Prog) (K n : Nat) : Prop :=
  ∀ (f : Nat) (fn : Fn) (d : Word) (ws : List Word) (fuel : Word) (answers : List Word) (r : Res) (s' : St)
    (k : Nat) (m : Mach),
    p[f]? = some fn → ws.length = fn.arity →
    eval p E.ctx n d fn.body (fn.enter ws fuel answers) = some (r, s') →
    k + 1 + fn.arity ≤ K → p.frame * d.toNat + fn.frame ≤ k + 1 →
    m.pc = fnPos p f → m.regs .rsp = E.addr k → m.regs .rbx = fuel → m.regs .r14 = d →
    m.regs .r12 = E.ctxBase → m.regs .r13 = BitVec.ofNat 64 E.ctx.length → m.regs .r15 = E.addr K →
    (∀ i w, ws[i]? = some w → m.mem (k + 1 + (fn.arity - 1 - i)) = w) →
    Session E K m → m.replies.map Reply.value = answers →
    ∃ m', Reach E m m' ∧
      (∀ j, k + 1 + fn.arity ≤ j → (j < K ∨ K + blockWords ≤ j) → m'.mem j = m.mem j) ∧
      match r.halted with
      | some h => HaltAt E K h s'.fuel m'
      | none => m'.pc = (m.mem k - E.codeBase).toNat ∧ m'.regs .rax = r.returned ∧
          m'.regs .rsp = E.addr (k + 1) ∧ m'.regs .rbp = m.regs .rbp ∧ m'.regs .rbx = s'.fuel ∧
          m'.regs .r14 = d ∧ m'.regs .r12 = E.ctxBase ∧
          m'.regs .r13 = BitVec.ofNat 64 E.ctx.length ∧ m'.regs .r15 = E.addr K ∧
          Session E K m' ∧ m'.replies.map Reply.value = s'.answers

/-! ## Building blocks -/

variable {fr : Frame}

theorem run_lea {t pos : Nat} {s : St} {m : Mach} {is} (ok : fr.Ok p K) (h : Rel E K fr s m)
    (hp : m.pc = pos) (ht : t ≤ fr.T)
    (at_ : At E pos (.lea .rsp .rbp (words (-(t : Int))) :: is)) :
    ∃ m', Reach E m m' ∧ Here E K fr t (pos + 7) s m' ∧ m'.mem = m.mem ∧ m'.regs .rax = m.regs .rax := by
  have hT := ok.temp_le
  have h20 := ok.temps20
  have ha : E.addr fr.b + (words (-(t : Int))).signExtend 64 = E.addr (fr.b - t) :=
    addr_offset (by omega) (by omega) (by omega)
  refine ⟨(m.set .rsp (E.addr (fr.b - t))).goto (pos + 7), .one at_ hp ?_,
    ⟨h.same rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl, rfl, rfl⟩, rfl, rfl⟩
  simp only [exec, Base.reg, h.rbp, ha, size]

theorem Keep.temp {t : Nat} {m m' : Mach} (ok : fr.Ok p K) (h : Keep K fr (t + 1) m m')
    (hl : fr.L - fr.A ≤ t) (ht : t + 1 ≤ fr.T) :
    m'.mem (fr.b - (t + 1)) = m.mem (fr.b - (t + 1)) := by
  have hT := ok.temp_le
  have hK := ok.top
  refine h _ (Nat.le_refl _) (.inl (by omega)) (fun i hi => ?_)
  have := ok.slot_ge hi hl
  omega

theorem Keep.of_push {t : Nat} {m m' : Mach} (ok : fr.Ok p K) (ht : t + 1 ≤ fr.T)
    (h : ∀ k, k ≠ fr.b - (t + 1) → m'.mem k = m.mem k) : Keep K fr t m m' := by
  have hT := ok.temp_le
  exact fun k hk _ _ => h k (by omega)

theorem test_self (w : Word) : (w &&& w == 0#64) = (w == 0#64) := by rw [BitVec.and_self]

theorem sim_right {n t pos kb kc : Nat} {y : Tm} {s s' : St} {r : Res} {m : Mach} {a : Word} {is}
    (G : Global E p K) (IH : SimTm E p K n) (ok : fr.Ok p K)
    (he : eval p E.ctx n fr.d y s = some (r, s')) (hl : fr.L - fr.A ≤ t)
    (hn : t + (1 + need y) ≤ fr.T) (hkb : kb < 2 ^ 31) (hkc : kc < 2 ^ 31)
    (at_ : At E pos (rightCode (fr.labels p) y (compile (fr.labels p) y (t + 1) (pos + 2) kb kc) ++ is))
    (h : Here E K fr t pos s m) (ha : m.regs .rax = a) :
    ∃ m', Reach E m m' ∧
      ((∃ b, r = .val b ∧ Here E K fr t (pos + rightLen y (len y)) s' m' ∧ m'.regs .rax = a ∧
        m'.regs .rcx = b ∧ Keep K fr t m m') ∨
      ((∀ w, r ≠ .val w) ∧ Post E K fr t pos kb kc r s' m m')) := by
  have general : atom? (fr.labels p) y = none → rightLen y (len y) = 2 + len y + 5 →
      ∃ m', Reach E m m' ∧
        ((∃ b, r = .val b ∧ Here E K fr t (pos + rightLen y (len y)) s' m' ∧ m'.regs .rax = a ∧
          m'.regs .rcx = b ∧ Keep K fr t m m') ∨
        ((∀ w, r ≠ .val w) ∧ Post E K fr t pos kb kc r s' m m')) := by
    intro hatom hlen
    simp only [rightCode, hatom, List.append_assoc, List.cons_append] at at_
    obtain ⟨m₁, r₁, h₁, _, temp₁, mem₁⟩ := run_push G ok h at_ hl (by omega)
    have at₁ : At E (pos + 2) _ := at_.tail
    obtain ⟨m₂, r₂, post₂⟩ := IH fr y s s' r (t + 1) (pos + 2) kb kc m₁ ok he (by omega) (by omega)
      hkb hkc at₁.left h₁
    have keep₁ : Keep K fr t m m₁ := .of_push ok (by omega) mem₁
    by_cases hv : ∃ w, r = .val w
    · obtain ⟨w, rfl⟩ := hv
      obtain ⟨keep₂, h₂, rax₂⟩ := post₂
      have at₂ := at₁.right
      rw [size_compile] at at₂
      obtain ⟨m₃, r₃, h₃, rcx₃, rax₃, mem₃⟩ := run_operands G ok h₂ at₂ (by omega)
      refine ⟨m₃, r₁.trans (r₂.trans r₃), .inl ⟨w, rfl, ?_, ?_, ?_, ?_⟩⟩
      · rw [hlen]
        have : pos + (2 + len y + 5) = pos + 2 + len y + 5 := by omega
        rw [this]; exact h₃
      · rw [rax₃, keep₂.temp ok hl (by omega), temp₁, ha]
      · rw [rcx₃, rax₂]
      · exact (keep₁.trans keep₂ (by omega)).trans (.of_mem mem₃) (Nat.le_refl t)
    · have hv : ∀ w, r ≠ .val w := fun w hw => hv ⟨w, hw⟩
      exact ⟨m₂, r₁.trans r₂, .inr ⟨hv, post₂.abnormal hv keep₁ (by omega)⟩⟩
  cases n with
  | zero => simp [eval] at he
  | succ n =>
    cases y with
    | lit w =>
      simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rcx w).goto (pos + 10)) rfl rfl rfl
        (fun r _ h2 _ => set_other h2)
      exact ⟨_, r₁, .inl ⟨w, rfl, h₁, ha, rfl, .of_mem rfl⟩⟩
    | var i =>
      simp only [eval, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨w, hw, rfl, rfl⟩ := he
      have hi : i < fr.L := by rw [← h.rel.len]; exact (List.getElem?_eq_some_iff.mp hw).1
      have hB := G.block
      have hs := ok.slot_lt i
      obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rcx w).goto (pos + 7))
        (by simp only [exec, Base.reg, h.rel.rbp, Frame.labels, ok.slot_addr hi,
              slot_addr G.stack (show fr.slot i < E.slots by omega), Option.map_some,
              h.rel.slots i w hw, size]) rfl rfl (fun r _ h2 _ => set_other h2)
      exact ⟨_, r₁, .inl ⟨w, rfl, h₁, ha, rfl, .of_mem rfl⟩⟩
    | ctxLen =>
      simp only [eval, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨r₁, h₁⟩ := h.scratch at_ (m' := (m.set .rcx (m.regs .r13)).goto (pos + 3)) rfl rfl rfl
        (fun r _ h2 _ => set_other h2)
      exact ⟨_, r₁, .inl ⟨_, rfl, h₁, ha, h.rel.r13, .of_mem rfl⟩⟩
    | _ => exact general rfl rfl

/-! ## Conditions -/

theorem sim_cnd {n : Nat} (G : Global E p K) (IH : SimTm E p K n) (IHc : SimCnd E p K n) :
    SimCnd E p K (n + 1) := by
  intro fr c s s' r t pos kb kc no m ok he hl hn hkb hkc hno at_ h
  cases c with
  | tm e =>
    simp only [needCnd] at hn
    simp only [compileCnd] at at_
    cases hx : eval p E.ctx n fr.d e s with
    | none => simp [evalCnd, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr e s s₁ rx t pos kb kc m ok hx hl hn hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨w, rfl⟩ := hv
        simp only [evalCnd, hx, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have at₁ := at_.right
        rw [size_compile] at at₁
        obtain ⟨r₂, h₂⟩ := h₁.scratch at₁
          (m' := (m₁.flags (some false) (some (w == 0#64))).goto (pos + len e + 3))
          (by simp only [exec, rax₁, test_self, size]) rfl rfl (fun _ _ _ _ => rfl)
        have at₂ : At E (pos + len e + 3) _ := at₁.tail
        by_cases hz : w = 0#64
        · subst hz
          refine ⟨_, r₁.trans (r₂.trans (jcc_taken at₂ G.small (by omega) rfl rfl hno)),
            keep₁.trans (.of_mem rfl) (Nat.le_refl t), ?_⟩
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
          exact h₂.goto
        · refine ⟨_, r₁.trans (r₂.trans (jcc_skipped at₂ rfl (by simp [Cond.holds, Mach.flags, Mach.goto, hz]))),
            keep₁.trans (.of_mem rfl) (Nat.le_refl t), ?_⟩
          have : (w != 0#64) = true := by simp [hz]
          simp only [this, ite_true]
          exact h₂.goto
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = .stop rx ∧ s' = s₁ := by
          cases rx <;> simp_all [evalCnd]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, hv, post₁.abnormal hv (.refl _ _ _ _) (Nat.le_refl t)⟩
  | cmp c x y =>
    simp only [needCnd] at hn
    simp only [compileCnd] at at_
    cases hx : eval p E.ctx n fr.d x s with
    | none => simp [evalCnd, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr x s s₁ rx t pos kb kc m ok hx hl (by omega) hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨a, rfl⟩ := hv
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have at₁ := at_.right
        rw [size_compile] at at₁
        cases hy : eval p E.ctx n fr.d y s₁ with
        | none => simp [evalCnd, hx, hy] at he
        | some q =>
          obtain ⟨ry, s₂⟩ := q
          obtain ⟨m₂, r₂, post₂⟩ := sim_right G IH ok hy hl (by omega) hkb hkc at₁ h₁ rax₁
          rcases post₂ with ⟨b, rfl, h₂, rax₂, rcx₂, keep₂⟩ | ⟨hv, post₂⟩
          · simp only [evalCnd, hx, hy, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have at₂ := at₁.right
            rw [size_rightCode, size_compile] at at₂
            let m₃ := (m₂.flags (some (decide (a.toNat < b.toNat))) (some (a - b == 0#64))).goto
              (pos + len x + rightLen y (len y) + 3)
            obtain ⟨r₃, h₃⟩ := h₂.scratch at₂ (m' := m₃)
              (by simp only [exec, execAlu, rax₂, rcx₂, size]; rfl) rfl rfl (fun _ _ _ _ => rfl)
            have at₃ : At E (pos + len x + rightLen y (len y) + 3) _ := at₂.tail
            have hc := neg_holds _ _ (cmp_holds c a b m₃ rfl rfl)
            have keep₃ : Keep K fr t m m₃ :=
              (keep₁.trans keep₂ (Nat.le_refl t)).trans (.of_mem rfl) (Nat.le_refl t)
            cases hd : c.holds a b with
            | true =>
              rw [hd] at hc
              refine ⟨_, r₁.trans (r₂.trans (r₃.trans (jcc_skipped at₃ rfl hc))), keep₃, ?_⟩
              simp only [ite_true, lenCnd]
              have : pos + (len x + (rightLen y (len y) + 9)) = pos + len x + rightLen y (len y) + 3 + 6 := by
                omega
              rw [this]; exact h₃.goto
            | false =>
              rw [hd] at hc
              refine ⟨_, r₁.trans (r₂.trans (r₃.trans (jcc_taken at₃ G.small (by omega) rfl hc hno))),
                keep₃, ?_⟩
              simp only [Bool.false_eq_true, ite_false]
              exact h₃.goto
          · have he : r = .stop ry ∧ s' = s₂ := by cases ry <;> simp_all [evalCnd]
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨m₂, r₁.trans r₂, hv, post₂.abnormal hv keep₁ (Nat.le_refl t)⟩
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = .stop rx ∧ s' = s₁ := by cases rx <;> simp_all [evalCnd]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, hv, post₁.abnormal hv (.refl _ _ _ _) (Nat.le_refl t)⟩
  | and a b =>
    simp only [needCnd] at hn
    simp only [compileCnd] at at_
    cases hx : evalCnd p E.ctx n fr.d a s with
    | none => simp [evalCnd, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IHc fr a s s₁ rx t pos kb kc no m ok hx hl (by omega) hkb hkc hno at_.left h
      cases rx with
      | stop rx =>
        simp only [evalCnd, hx, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, post₁⟩
      | holds v =>
        cases v with
        | false =>
          simp only [evalCnd, hx, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨m₁, r₁, post₁⟩
        | true =>
          simp only [evalCnd, hx] at he
          obtain ⟨keep₁, h₁⟩ := post₁
          have at₁ := at_.right
          rw [size_compileCnd] at at₁
          obtain ⟨m₂, r₂, post₂⟩ := IHc fr b s₁ s' r t (pos + lenCnd a) kb kc no m₁ ok he hl (by omega)
            hkb hkc hno at₁ h₁
          refine ⟨m₂, r₁.trans r₂, ?_⟩
          cases r with
          | stop r => exact ⟨post₂.1, post₂.2.abnormal post₂.1 keep₁ (Nat.le_refl t)⟩
          | holds v =>
            refine ⟨keep₁.trans post₂.1 (Nat.le_refl t), ?_⟩
            have := post₂.2
            rw [Nat.add_assoc] at this
            exact this

/-! ## Arguments -/

theorem sim_args {n : Nat} (G : Global E p K) (IH : SimTm E p K n) (IHa : SimArgs E p K n) :
    SimArgs E p K (n + 1) := by
  intro fr args s s' r t pos kb kc m ok he hl hn hkb hkc at_ h
  cases args with
  | nil =>
    simp only [evalArgs, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, .refl m, rfl, by simp only [needArgs] at hn; exact hn, .refl _ _ _ _, h, by simp⟩
  | cons e es =>
    simp only [needArgs] at hn
    simp only [compileArgs] at at_
    cases hx : eval p E.ctx n fr.d e s with
    | none => simp [evalArgs, hx] at he
    | some q =>
      obtain ⟨rx, s₁⟩ := q
      obtain ⟨m₁, r₁, post₁⟩ := IH fr e s s₁ rx t pos kb kc m ok hx hl (by omega) hkb hkc at_.left h
      by_cases hv : ∃ w, rx = .val w
      · obtain ⟨a, rfl⟩ := hv
        obtain ⟨keep₁, h₁, rax₁⟩ := post₁
        have at₁ := at_.right
        rw [size_compile] at at₁
        obtain ⟨m₂, r₂, h₂, _, temp₂, mem₂⟩ := run_push G ok h₁ at₁ hl (by omega)
        have keep₂ : Keep K fr t m₁ m₂ := .of_push ok (by omega) mem₂
        have at₂ : At E (pos + len e + 2) _ := at₁.tail
        cases hy : evalArgs p E.ctx n fr.d es s₁ with
        | none => simp [evalArgs, hx, hy] at he
        | some q =>
          obtain ⟨ry, s₂⟩ := q
          obtain ⟨m₃, r₃, post₃⟩ := IHa fr es s₁ s₂ ry (t + 1) (pos + len e + 2) kb kc m₂ ok hy (by omega)
            (by omega) hkb hkc at₂ h₂
          have keep₀ := keep₁.trans keep₂ (Nat.le_refl t)
          cases ry with
          | stop ry =>
            simp only [evalArgs, hx, hy, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨m₃, r₁.trans (r₂.trans r₃), post₃.1, post₃.2.abnormal post₃.1 keep₀ (by omega)⟩
          | vals ws =>
            simp only [evalArgs, hx, hy, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨len₃, fit₃, keep₃, h₃, vals₃⟩ := post₃
            refine ⟨m₃, r₁.trans (r₂.trans r₃), by simp [len₃], by simp only [List.length_cons]; omega,
              keep₀.trans keep₃ (by omega), ?_, ?_⟩
            · have e1 : t + (e :: es).length = t + 1 + es.length := by simp only [List.length_cons]; omega
              have e2 : pos + lenArgs (e :: es) = pos + len e + 2 + lenArgs es := by
                simp only [lenArgs]; omega
              rw [e1, e2]; exact h₃
            · intro i w hw
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
                subst hw
                rw [Nat.add_zero, keep₃.temp ok hl (by omega), temp₂, rax₁]
              | succ i =>
                have := vals₃ i w (by simpa using hw)
                have e1 : t + 1 + (i + 1) = t + 1 + 1 + i := by omega
                rw [e1]; exact this
      · have hv : ∀ w, rx ≠ .val w := fun w hw => hv ⟨w, hw⟩
        have he : r = .stop rx ∧ s' = s₁ := by cases rx <;> simp_all [evalArgs]
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨m₁, r₁, hv, post₁.abnormal hv (.refl _ _ _ _) (Nat.le_refl t)⟩

end

end BloodJit
