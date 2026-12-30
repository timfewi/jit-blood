import BloodJit.Total

/-!
# Fuel bounds the number of requests

Every host call takes one unit of fuel, so a program cannot ask its host more often than it
has fuel, whatever the host answers.
-/

namespace BloodJit

/-- One for a result that is a request to the host. -/
def Res.asks : Res → Nat
  | .halt (.ask _ _) => 1
  | _ => 0

def ArgRes.asks : ArgRes → Nat
  | .stop r => r.asks
  | .vals _ => 0

def CndRes.asks : CndRes → Nat
  | .stop r => r.asks
  | .holds _ => 0

/-- The fuel spent between two states pays for the answers taken and an open request. -/
def Paid (s s' : St) (asks : Nat) : Prop :=
  s'.fuel.toNat + s.answers.length + asks ≤ s.fuel.toNat + s'.answers.length

/-- No answer is left over when a request is open. -/
def Open (s : St) (asks : Nat) : Prop := asks ≠ 0 → s.answers = []

def Pays (s s' : St) (asks : Nat) : Prop := Paid s s' asks ∧ Open s' asks

theorem Pays.refl (s : St) : Pays s s 0 := ⟨Nat.le_refl _, fun h => absurd rfl h⟩

theorem Pays.trans {s s₁ s' : St} {k j : Nat} (h : Pays s s₁ j) (h' : Pays s₁ s' k) : Pays s s' k :=
  ⟨by have := h.1; have := h'.1; unfold Paid at *; omega, h'.2⟩

/-- Fuel spent without an answer in return. -/
theorem Pays.spend {s : St} (h : s.fuel ≠ 0#64) : Pays s { s with fuel := s.fuel - 1#64 } 0 :=
  ⟨by have := fuel_pred h; unfold Paid; simp only; omega, fun h => absurd rfl h⟩

theorem Pays.locals {s s' : St} {k : Nat} (ws : List Word) (h : Pays s s' k) :
    Pays s { s' with locals := ws } k := h

section
variable {p : Prog} {ctx : List Byte}

theorem pays_succ {n : Nat}
    (it : ∀ d tm s r s', eval p ctx n d tm s = some (r, s') → Pays s s' r.asks)
    (ia : ∀ d args s r s', evalArgs p ctx n d args s = some (r, s') → Pays s s' r.asks)
    (ic : ∀ d c s r s', evalCnd p ctx n d c s = some (r, s') → Pays s s' r.asks) :
    ∀ d tm s r s', eval p ctx (n + 1) d tm s = some (r, s') → Pays s s' r.asks := by
  intro d tm s r s' h
  cases tm with
  | lit w | ctxLen | brk | cont | stop t =>
    simp only [eval, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _
  | var i =>
    simp only [eval, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    exact .refl _
  | ctxAt e =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      have paid := it _ _ _ _ _ h₁
      split at h <;> cases h <;> exact paid
    · exact it _ _ _ _ _ h
  | bin op x y =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      split at h
      · rename_i h₂
        have paid := (it _ _ _ _ _ h₁).trans (it _ _ _ _ _ h₂)
        split at h <;> cases h <;> exact paid
      · exact (it _ _ _ _ _ h₁).trans (it _ _ _ _ _ h)
    · exact it _ _ _ _ _ h
  | set i e =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      split at h
      · cases h; exact (it _ _ _ _ _ h₁).locals _
      · cases h
    · exact it _ _ _ _ _ h
  | seq x y =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      exact (it _ _ _ _ _ h₁).trans (it _ _ _ _ _ h)
    · exact it _ _ _ _ _ h
  | ret e =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      have paid := it _ _ _ _ _ h₁
      cases h
      exact paid
    · exact it _ _ _ _ _ h
  | ite c x y =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      exact (ic _ _ _ _ _ h₁).trans (it _ _ _ _ _ h)
    · rename_i h₁
      exact (ic _ _ _ _ _ h₁).trans (it _ _ _ _ _ h)
    · rename_i h₁
      cases h
      exact ic _ _ _ _ _ h₁
    · cases h
  | loop c b =>
    simp only [eval] at h
    split at h
    · cases h; exact .refl _
    · rename_i hq
      refine (Pays.spend hq).trans ?_
      split at h
      · rename_i h₁
        refine (ic _ _ _ _ _ h₁).trans ?_
        split at h
        · rename_i h₂; exact (it _ _ _ _ _ h₂).trans (it _ _ _ _ _ h)
        · rename_i h₂; exact (it _ _ _ _ _ h₂).trans (it _ _ _ _ _ h)
        · rename_i h₂; have paid := it _ _ _ _ _ h₂; cases h; exact paid
        · exact it _ _ _ _ _ h
      · rename_i h₁; have paid := ic _ _ _ _ _ h₁; cases h; exact paid
      · rename_i h₁; exact (ic _ _ _ _ _ h₁).trans (it _ _ _ _ _ h)
      · rename_i h₁; have paid := ic _ _ _ _ _ h₁; cases h; exact paid
      · rename_i h₁; have paid := ic _ _ _ _ _ h₁; cases h; exact paid
      · cases h
  | call f args =>
    simp only [eval] at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i h₁
          refine (ia _ _ _ _ _ h₁).trans ?_
          split at h
          · cases h; exact .refl _
          · split at h
            · cases h; exact .refl _
            · rename_i hq
              refine (Pays.spend hq).trans ?_
              split at h <;> first | (cases h; done) | (rename_i h₂; have paid := it _ _ _ _ _ h₂; cases h; exact paid)
        · rename_i h₁; have paid := ia _ _ _ _ _ h₁; cases h; exact paid
        · cases h
      · cases h
  | host f args =>
    simp only [eval] at h
    split at h
    · rename_i h₁
      refine (ia _ _ _ _ _ h₁).trans ?_
      split at h
      · cases h; exact .refl _
      · rename_i hq
        have := fuel_pred hq
        split at h
        · rename_i ha
          cases h
          exact ⟨by unfold Paid; simp only [Res.asks]; omega, fun _ => ha⟩
        · rename_i ha
          cases h
          exact ⟨by unfold Paid; simp only [Res.asks, ha, List.length_cons]; omega, fun h => absurd rfl h⟩
    · rename_i h₁; have paid := ia _ _ _ _ _ h₁; cases h; exact paid
    · cases h

theorem pays (n : Nat) :
    (∀ d tm s r s', eval p ctx n d tm s = some (r, s') → Pays s s' r.asks) ∧
    (∀ d args s r s', evalArgs p ctx n d args s = some (r, s') → Pays s s' r.asks) ∧
    (∀ d c s r s', evalCnd p ctx n d c s = some (r, s') → Pays s s' r.asks) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ _ h <;> simp [eval, evalArgs, evalCnd] at h
  | succ n ih =>
    obtain ⟨it, ia, ic⟩ := ih
    refine ⟨pays_succ it ia ic, ?_, ?_⟩
    · intro d args s r s' h
      cases args with
      | nil => simp only [evalArgs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
      | cons e es =>
        simp only [evalArgs] at h
        split at h
        · rename_i h₁
          refine (it _ _ _ _ _ h₁).trans ?_
          split at h
          · rename_i h₂; have paid := ia _ _ _ _ _ h₂; cases h; exact paid
          · exact ia _ _ _ _ _ h
        · rename_i h₁; have paid := it _ _ _ _ _ h₁; cases h; exact paid
        · cases h
    · intro d c s r s' h
      cases c with
      | tm e =>
        simp only [evalCnd] at h
        split at h
        · rename_i h₁; have paid := it _ _ _ _ _ h₁; cases h; exact paid
        · rename_i h₁; have paid := it _ _ _ _ _ h₁; cases h; exact paid
        · cases h
      | cmp op x y =>
        simp only [evalCnd] at h
        split at h
        · rename_i h₁
          refine (it _ _ _ _ _ h₁).trans ?_
          split at h
          · rename_i h₂; have paid := it _ _ _ _ _ h₂; cases h; exact paid
          · rename_i h₂; have paid := it _ _ _ _ _ h₂; cases h; exact paid
          · cases h
        · rename_i h₁; have paid := it _ _ _ _ _ h₁; cases h; exact paid
        · cases h
      | and a b =>
        simp only [evalCnd] at h
        split at h
        · rename_i h₁; exact (ic _ _ _ _ _ h₁).trans (ic _ _ _ _ _ h)
        · exact ic _ _ _ _ _ h

/-- A request after `answers` answers has cost at least one unit of fuel for each of them and
one for itself. -/
theorem requests_bounded {main : Nat} {args answers ws : List Word} {fuel depth f left : Word} {n : Nat}
    (h : runFn p ctx main args answers fuel depth n = some (.ask f ws left)) :
    left.toNat + answers.length + 1 ≤ fuel.toNat := by
  unfold runFn at h
  split at h
  · cases h
  · split at h
    · split at h <;> first
        | (cases h; done)
        | (rename_i h₁
           cases h
           have paid := (pays n).1 _ _ _ _ _ h₁
           have none_left := paid.2 (by simp [Res.asks])
           have := paid.1
           simp only [Paid, Fn.enter, Res.asks, none_left, List.length_nil] at this
           omega)
    · cases h

end

end BloodJit
