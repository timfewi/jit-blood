import BloodJit.Core

/-!
# Every well-formed program has exactly one outcome
-/

namespace BloodJit

mutual

/-- Variables are in range and calls match the arity of an existing function. -/
def Tm.wf (find : Nat → Option Fn) (locals : Nat) : Tm → Bool
  | .lit _ | .ctxLen | .brk | .cont | .stop _ => true
  | .var i => i < locals
  | .ctxAt e | .ret e => e.wf find locals
  | .bin _ x y | .seq x y => x.wf find locals && y.wf find locals
  | .set i e => i < locals && e.wf find locals
  | .ite c x y => c.wf find locals && (x.wf find locals && y.wf find locals)
  | .loop c b => c.wf find locals && b.wf find locals
  | .call f args => (match find f with
      | some fn => args.length == fn.arity
      | none => false) && argsWf find locals args
  | .host _ args => argsWf find locals args

def argsWf (find : Nat → Option Fn) (locals : Nat) : List Tm → Bool
  | [] => true
  | e :: es => e.wf find locals && argsWf find locals es

def Cnd.wf (find : Nat → Option Fn) (locals : Nat) : Cnd → Bool
  | .tm e => e.wf find locals
  | .cmp _ x y => x.wf find locals && y.wf find locals
  | .and a b => a.wf find locals && b.wf find locals

end

def Prog.wf (p : Prog) : Bool := p.all fun fn => fn.arity ≤ fn.locals && fn.body.wf (p[·]?) fn.locals

section
variable {p : Prog} {ctx : List Byte}

/-! ## A larger step index never changes a result -/

theorem mono_succ (n : Nat) :
    (∀ d tm s q, eval p ctx n d tm s = some q → eval p ctx (n + 1) d tm s = some q) ∧
    (∀ d args s q, evalArgs p ctx n d args s = some q → evalArgs p ctx (n + 1) d args s = some q) ∧
    (∀ d c s q, evalCnd p ctx n d c s = some q → evalCnd p ctx (n + 1) d c s = some q) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ h <;> simp [eval, evalArgs, evalCnd] at h
  | succ n ih =>
    obtain ⟨it, ia, ic⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro d tm s q h
      cases tm <;> rw [eval] at h ⊢ <;> grind
    · intro d args s q h
      cases args <;> rw [evalArgs] at h ⊢ <;> grind
    · intro d c s q h
      cases c <;> rw [evalCnd] at h ⊢ <;> grind

theorem mono {n m : Nat} (h : n ≤ m) :
    (∀ d tm s q, eval p ctx n d tm s = some q → eval p ctx m d tm s = some q) ∧
    (∀ d args s q, evalArgs p ctx n d args s = some q → evalArgs p ctx m d args s = some q) ∧
    (∀ d c s q, evalCnd p ctx n d c s = some q → evalCnd p ctx m d c s = some q) := by
  induction h with
  | refl => exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  | step _ ih =>
    obtain ⟨st, sa, sc⟩ := mono_succ (p := p) (ctx := ctx) _
    exact ⟨fun _ _ _ _ h => st _ _ _ _ (ih.1 _ _ _ _ h), fun _ _ _ _ h => sa _ _ _ _ (ih.2.1 _ _ _ _ h),
      fun _ _ _ _ h => sc _ _ _ _ (ih.2.2 _ _ _ _ h)⟩

theorem runFn_unique {f : Nat} {args answers : List Word} {fuel depth : Word} {n m : Nat} {a b : Outcome}
    (ha : runFn p ctx f args answers fuel depth n = some a) (hb : runFn p ctx f args answers fuel depth m = some b) :
    a = b := by
  have lift : ∀ {n m : Nat} {a : Outcome}, n ≤ m → runFn p ctx f args answers fuel depth n = some a →
      runFn p ctx f args answers fuel depth m = some a := by
    intro n m a h ha
    have := (mono (p := p) (ctx := ctx) h).1
    unfold runFn at ha ⊢
    grind
  have h₁ := lift (Nat.le_max_left n m) ha
  have h₂ := lift (Nat.le_max_right n m) hb
  exact Option.some.inj (h₁.symm.trans h₂)

/-! ## Termination -/

theorem args_length {d : Word} : ∀ {n : Nat} {args : List Tm} {s s' : St} {ws : List Word},
    evalArgs p ctx n d args s = some (.vals ws, s') → ws.length = args.length := by
  intro n
  induction n with
  | zero => intro args s s' ws h; simp [evalArgs] at h
  | succ n ih =>
    intro args s s' ws h
    cases args with
    | nil => simp only [evalArgs, Option.some.injEq, Prod.mk.injEq, ArgRes.vals.injEq] at h; simp [← h.1]
    | cons e es => rw [evalArgs] at h; grind

def Ends (p : Prog) (ctx : List Byte) (N : Nat) : Prop :=
  ∀ (d : Word) (L : Nat) (tm : Tm) (s : St), tm.wf (p[·]?) L = true → s.locals.length = L → s.fuel.toNat ≤ N →
    ∃ n r s', eval p ctx n d tm s = some (r, s') ∧ s'.fuel.toNat ≤ s.fuel.toNat ∧ s'.locals.length = L

theorem fuel_pred {w : Word} (h : w ≠ 0#64) : (w - 1#64).toNat + 1 = w.toNat := by
  have h0 : w.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  have := w.isLt
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

mutual

theorem ends_tm (hp : p.wf = true) {N : Nat} (H : ∀ M, M < N → Ends p ctx M) (d : Word) (L : Nat) :
    ∀ (tm : Tm) (s : St), tm.wf (p[·]?) L = true → s.locals.length = L → s.fuel.toNat ≤ N →
    ∃ n r s', eval p ctx n d tm s = some (r, s') ∧ s'.fuel.toNat ≤ s.fuel.toNat ∧ s'.locals.length = L
  | .lit w, s, _, hl, _ => ⟨1, .val w, s, by simp [eval], Nat.le_refl _, hl⟩
  | .ctxLen, s, _, hl, _ => ⟨1, _, s, by simp only [eval] <;> rfl, Nat.le_refl _, hl⟩
  | .brk, s, _, hl, _ => ⟨1, .brk, s, by simp [eval], Nat.le_refl _, hl⟩
  | .cont, s, _, hl, _ => ⟨1, .cont, s, by simp [eval], Nat.le_refl _, hl⟩
  | .stop t, s, _, hl, _ => ⟨1, .halt (.trap t), s, by simp [eval], Nat.le_refl _, hl⟩
  | .var i, s, hw, hl, _ => by
    simp only [Tm.wf, decide_eq_true_eq] at hw
    exact ⟨1, .val (s.locals[i]'(by omega)), s, by simp [eval, List.getElem?_eq_getElem (show i < s.locals.length by omega)],
      Nat.le_refl _, hl⟩
  | .ctxAt e, s, hw, hl, hN => by
    simp only [Tm.wf] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L e s hw hl hN
    cases r with
    | val w =>
      cases hb : ctx[w.toNat]? with
      | none => exact ⟨n + 1, .halt (.trap .bounds), s₁, by simp [eval, h, hb], hf, hl₁⟩
      | some b => exact ⟨n + 1, _, s₁, by simp only [eval, h, hb] <;> rfl, hf, hl₁⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
  | .ret e, s, hw, hl, hN => by
    simp only [Tm.wf] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L e s hw hl hN
    cases r <;> exact ⟨n + 1, _, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
  | .set i e, s, hw, hl, hN => by
    simp only [Tm.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L e s hw.2 hl hN
    cases r with
    | val w =>
      exact ⟨n + 1, .val w, { s₁ with locals := s₁.locals.set i w }, by simp [eval, h, hl₁, hw.1], hf, by simp [hl₁]⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
  | .bin op x y, s, hw, hl, hN => by
    simp only [Tm.wf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L x s hw.1 hl hN
    cases r with
    | val a =>
      obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L y s₁ hw.2 hl₁ (by omega)
      have h := (mono (Nat.le_max_left n m)).1 _ _ _ _ h
      have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
      cases r with
      | val b =>
        cases ho : op.eval a b with
        | ok w => exact ⟨max n m + 1, .val w, s₂, by simp only [eval, h, h₂, ho] <;> rfl, by omega, hl₂⟩
        | error t => exact ⟨max n m + 1, .halt (.trap t), s₂, by simp only [eval, h, h₂, ho] <;> rfl, by omega, hl₂⟩
      | _ => exact ⟨max n m + 1, _, s₂, by simp only [eval, h, h₂] <;> rfl, by omega, hl₂⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
  | .seq x y, s, hw, hl, hN => by
    simp only [Tm.wf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L x s hw.1 hl hN
    cases r with
    | val a =>
      obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L y s₁ hw.2 hl₁ (by omega)
      have h := (mono (Nat.le_max_left n m)).1 _ _ _ _ h
      have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
      exact ⟨max n m + 1, r, s₂, by simp only [eval, h, h₂] <;> rfl, by omega, hl₂⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
  | .ite c x y, s, hw, hl, hN => by
    simp only [Tm.wf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_cnd hp H d L c s hw.1 hl hN
    cases r with
    | stop r => exact ⟨n + 1, r, s₁, by simp only [eval, h] <;> rfl, hf, hl₁⟩
    | holds v =>
      cases v with
      | true =>
        obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L x s₁ hw.2.1 hl₁ (by omega)
        have h := (mono (Nat.le_max_left n m)).2.2 _ _ _ _ h
        have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
        exact ⟨max n m + 1, r, s₂, by simp only [eval, h, h₂] <;> rfl, by omega, hl₂⟩
      | false =>
        obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L y s₁ hw.2.2 hl₁ (by omega)
        have h := (mono (Nat.le_max_left n m)).2.2 _ _ _ _ h
        have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
        exact ⟨max n m + 1, r, s₂, by simp only [eval, h, h₂] <;> rfl, by omega, hl₂⟩
  | .loop c b, s, hw, hl, hN => by
    have hw₀ := hw
    simp only [Tm.wf, Bool.and_eq_true] at hw
    by_cases hq : s.fuel = 0#64
    · exact ⟨1, .halt (.trap .fuel), s, by simp [eval, hq], Nat.le_refl _, hl⟩
    · have hpred := fuel_pred hq
      obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_cnd hp H d L c { s with fuel := s.fuel - 1#64 } hw.1 hl
        (by simp only; omega)
      simp only at hf
      have again : ∀ s₂ : St, s₂.fuel.toNat ≤ s₁.fuel.toNat → s₂.locals.length = L →
          ∃ n r s', eval p ctx n d (.loop c b) s₂ = some (r, s') ∧ s'.fuel.toNat ≤ s₂.fuel.toNat ∧
            s'.locals.length = L :=
        fun s₂ h₂ hl₂ => H s₂.fuel.toNat (by omega) d L (.loop c b) s₂ hw₀ hl₂ (Nat.le_refl _)
      cases r with
      | stop r =>
        cases r with
        | cont =>
          obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := again s₁ (Nat.le_refl _) hl₁
          have h := (mono (Nat.le_max_left n m)).2.2 _ _ _ _ h
          have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
          exact ⟨max n m + 1, r, s₂, by rw [eval]; simp only [hq, ite_false, h, h₂] <;> rfl, by omega, hl₂⟩
        | _ => exact ⟨n + 1, _, s₁, by rw [eval]; simp only [hq, ite_false, h] <;> rfl, by omega, hl₁⟩
      | holds v =>
        cases v with
        | false => exact ⟨n + 1, .val 0#64, s₁, by rw [eval]; simp only [hq, ite_false, h] <;> rfl, by omega, hl₁⟩
        | true =>
          obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L b s₁ hw.2 hl₁ (by omega)
          have continue_ : (∀ k q, eval p ctx k d (.loop c b) s₂ = some q → n ≤ k → m ≤ k →
              eval p ctx (k + 1) d (.loop c b) s = some q) →
              ∃ n r s', eval p ctx n d (.loop c b) s = some (r, s') ∧ s'.fuel.toNat ≤ s.fuel.toNat ∧
                s'.locals.length = L := by
            intro hstep
            obtain ⟨k, r, s₃, h₃, hf₃, hl₃⟩ := again s₂ (by omega) hl₂
            have h₃ := (mono (Nat.le_max_left k (max n m))).1 _ _ _ _ h₃
            exact ⟨_, r, s₃, hstep _ _ h₃ (by omega) (by omega), by omega, hl₃⟩
          cases r with
          | val w =>
            refine continue_ fun k q hk hn hm => ?_
            rw [eval]; simp only [hq, ite_false, (mono hn).2.2 _ _ _ _ h, (mono hm).1 _ _ _ _ h₂, hk] <;> rfl
          | cont =>
            refine continue_ fun k q hk hn hm => ?_
            rw [eval]; simp only [hq, ite_false, (mono hn).2.2 _ _ _ _ h, (mono hm).1 _ _ _ _ h₂, hk] <;> rfl
          | _ =>
            have h := (mono (Nat.le_max_left n m)).2.2 _ _ _ _ h
            have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
            exact ⟨max n m + 1, _, s₂, by rw [eval]; simp only [hq, ite_false, h, h₂] <;> rfl, by omega, hl₂⟩
  | .call f args, s, hw, hl, hN => by
    simp only [Tm.wf, Bool.and_eq_true] at hw
    cases hf : p[f]? with
    | none => simp [hf] at hw
    | some fn =>
      simp only [hf, beq_iff_eq] at hw
      obtain ⟨n, r, s₁, h, hfu, hl₁⟩ := ends_args hp H d L args s hw.2 hl hN
      cases r with
      | stop r => exact ⟨n + 1, r, s₁, by simp only [eval, hf, hw.1, ite_true, h] <;> rfl, hfu, hl₁⟩
      | vals ws =>
        by_cases hd : d = 0#64
        · subst hd
          exact ⟨n + 1, .halt (.trap .depth), s₁, by simp only [eval, hf, hw.1, ite_true, h] <;> rfl, hfu, hl₁⟩
        · by_cases hq : s₁.fuel = 0#64
          · exact ⟨n + 1, .halt (.trap .fuel), s₁, by simp only [eval, hf, hw.1, ite_true, h, hd, hq, ite_false] <;> rfl, hfu, hl₁⟩
          · have hpred := fuel_pred hq
            have hfn := List.all_eq_true.mp hp fn (List.mem_of_getElem? hf)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn
            have hws : ws.length = fn.arity := by rw [args_length h, hw.1]
            obtain ⟨m, r, s₂, h₂, hf₂, _⟩ := H (s₁.fuel - 1#64).toNat (by omega) (d - 1#64) fn.locals fn.body
              (fn.enter ws (s₁.fuel - 1#64) s₁.answers) hfn.2
              (by simp only [Fn.enter, List.length_append, List.length_replicate, hws]; omega) (Nat.le_refl _)
            simp only [Fn.enter] at hf₂
            have h := (mono (Nat.le_max_left n m)).2.1 _ _ _ _ h
            have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
            cases r <;>
              exact ⟨max n m + 1, _, s₁.after s₂,
                by simp only [eval, hf, hw.1, ite_true, h, hd, hq, ite_false, h₂] <;> rfl,
                by simp only [St.after]; omega, hl₁⟩
  | .host f args, s, hw, hl, hN => by
    simp only [Tm.wf] at hw
    obtain ⟨n, r, s₁, h, hfu, hl₁⟩ := ends_args hp H d L args s hw hl hN
    cases r with
    | stop r => exact ⟨n + 1, r, s₁, by simp only [eval, h] <;> rfl, hfu, hl₁⟩
    | vals ws =>
      by_cases hq : s₁.fuel = 0#64
      · exact ⟨n + 1, .halt (.trap .fuel), s₁, by simp only [eval, h, hq, ite_true] <;> rfl, hfu, hl₁⟩
      · have hpred := fuel_pred hq
        cases ha : s₁.answers with
        | nil =>
          exact ⟨n + 1, .halt (.ask f ws), { s₁ with fuel := s₁.fuel - 1#64 },
            by simp only [eval, h, hq, ite_false, ha], by simp only; omega, hl₁⟩
        | cons w rest =>
          exact ⟨n + 1, .val w, { s₁ with fuel := s₁.fuel - 1#64, answers := rest },
            by simp only [eval, h, hq, ite_false, ha], by simp only; omega, hl₁⟩

theorem ends_args (hp : p.wf = true) {N : Nat} (H : ∀ M, M < N → Ends p ctx M) (d : Word) (L : Nat) :
    ∀ (args : List Tm) (s : St), argsWf (p[·]?) L args = true → s.locals.length = L → s.fuel.toNat ≤ N →
    ∃ n r s', evalArgs p ctx n d args s = some (r, s') ∧ s'.fuel.toNat ≤ s.fuel.toNat ∧ s'.locals.length = L
  | [], s, _, hl, _ => ⟨1, .vals [], s, by simp [evalArgs], Nat.le_refl _, hl⟩
  | e :: es, s, hw, hl, hN => by
    simp only [argsWf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L e s hw.1 hl hN
    cases r with
    | val a =>
      obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_args hp H d L es s₁ hw.2 hl₁ (by omega)
      have h := (mono (Nat.le_max_left n m)).1 _ _ _ _ h
      have h₂ := (mono (Nat.le_max_right n m)).2.1 _ _ _ _ h₂
      cases r <;> exact ⟨max n m + 1, _, s₂, by simp only [evalArgs, h, h₂] <;> rfl, by omega, hl₂⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [evalArgs, h] <;> rfl, hf, hl₁⟩

theorem ends_cnd (hp : p.wf = true) {N : Nat} (H : ∀ M, M < N → Ends p ctx M) (d : Word) (L : Nat) :
    ∀ (c : Cnd) (s : St), c.wf (p[·]?) L = true → s.locals.length = L → s.fuel.toNat ≤ N →
    ∃ n r s', evalCnd p ctx n d c s = some (r, s') ∧ s'.fuel.toNat ≤ s.fuel.toNat ∧ s'.locals.length = L
  | .tm e, s, hw, hl, hN => by
    simp only [Cnd.wf] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L e s hw hl hN
    cases r <;> exact ⟨n + 1, _, s₁, by simp only [evalCnd, h] <;> rfl, hf, hl₁⟩
  | .cmp c x y, s, hw, hl, hN => by
    simp only [Cnd.wf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_tm hp H d L x s hw.1 hl hN
    cases r with
    | val a =>
      obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_tm hp H d L y s₁ hw.2 hl₁ (by omega)
      have h := (mono (Nat.le_max_left n m)).1 _ _ _ _ h
      have h₂ := (mono (Nat.le_max_right n m)).1 _ _ _ _ h₂
      cases r <;> exact ⟨max n m + 1, _, s₂, by simp only [evalCnd, h, h₂] <;> rfl, by omega, hl₂⟩
    | _ => exact ⟨n + 1, _, s₁, by simp only [evalCnd, h] <;> rfl, hf, hl₁⟩
  | .and a b, s, hw, hl, hN => by
    simp only [Cnd.wf, Bool.and_eq_true] at hw
    obtain ⟨n, r, s₁, h, hf, hl₁⟩ := ends_cnd hp H d L a s hw.1 hl hN
    cases r with
    | stop r => exact ⟨n + 1, _, s₁, by simp only [evalCnd, h] <;> rfl, hf, hl₁⟩
    | holds v =>
      cases v with
      | false => exact ⟨n + 1, _, s₁, by simp only [evalCnd, h] <;> rfl, hf, hl₁⟩
      | true =>
        obtain ⟨m, r, s₂, h₂, hf₂, hl₂⟩ := ends_cnd hp H d L b s₁ hw.2 hl₁ (by omega)
        have h := (mono (Nat.le_max_left n m)).2.2 _ _ _ _ h
        have h₂ := (mono (Nat.le_max_right n m)).2.2 _ _ _ _ h₂
        exact ⟨max n m + 1, _, s₂, by simp only [evalCnd, h, h₂] <;> rfl, by omega, hl₂⟩

end

theorem ends (hp : p.wf = true) (N : Nat) : Ends p ctx N := by
  induction N using Nat.strongRecOn with
  | _ N ih => exact fun d L tm s => ends_tm hp ih d L tm s

/-- A well-formed program always produces an outcome. -/
theorem runFn_total (hp : p.wf = true) {f : Nat} {fn : Fn} (hf : p[f]? = some fn)
    (args answers : List Word) (ha : args.length = fn.arity) (fuel depth : Word) :
    ∃ n out, runFn p ctx f args answers fuel depth n = some out := by
  have hfn := List.all_eq_true.mp hp fn (List.mem_of_getElem? hf)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn
  obtain ⟨n, r, s', h, _, _⟩ := ends (ctx := ctx) hp fuel.toNat depth fn.locals fn.body
    (fn.enter args fuel answers) hfn.2
    (by simp only [Fn.enter, List.length_append, List.length_replicate, ha]; omega) (Nat.le_refl _)
  rcases r with _ | _ | _ | _ | (_ | _) <;> exact ⟨n, _, by simp only [runFn, hf, ha, ite_true, h] <;> rfl⟩

end

end BloodJit
