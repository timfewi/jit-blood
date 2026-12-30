import BloodJit.Main

/-!
# The host can read only one outcome

A request in the control block names a function of the host and points to the arguments on
the stack, but it holds no count. The host knows the count from the function. If the program
calls every function with the count that the host expects, the control block and these
arguments fit one outcome only.
-/

namespace BloodJit

/-- How many arguments each function of the host takes. -/
abbrev Signature := Word → Option Nat

mutual

/-- Every host call has the number of arguments that `sig` demands. -/
def Tm.obeys (sig : Signature) : Tm → Bool
  | .lit _ | .var _ | .ctxLen | .brk | .cont | .stop _ => true
  | .ctxAt e | .set _ e | .ret e => e.obeys sig
  | .bin _ x y | .seq x y => x.obeys sig && y.obeys sig
  | .ite c x y => c.obeys sig && (x.obeys sig && y.obeys sig)
  | .loop c b => c.obeys sig && b.obeys sig
  | .call _ args => argsObey sig args
  | .host f args => sig f == some args.length && argsObey sig args

def argsObey (sig : Signature) : List Tm → Bool
  | [] => true
  | e :: es => e.obeys sig && argsObey sig es

def Cnd.obeys (sig : Signature) : Cnd → Bool
  | .tm e => e.obeys sig
  | .cmp _ x y => x.obeys sig && y.obeys sig
  | .and a b => a.obeys sig && b.obeys sig

end

def Prog.obeys (sig : Signature) (p : Prog) : Bool := p.all fun fn => fn.body.obeys sig

def Res.obeys (sig : Signature) : Res → Prop
  | .halt (.ask f ws) => sig f = some ws.length
  | _ => True

def ArgRes.obeys (sig : Signature) : ArgRes → Prop
  | .stop r => r.obeys sig
  | .vals _ => True

def CndRes.obeys (sig : Signature) : CndRes → Prop
  | .stop r => r.obeys sig
  | .holds _ => True

def Outcome.obeys (sig : Signature) : Outcome → Prop
  | .ask f ws _ => sig f = some ws.length
  | _ => True

section
variable {p : Prog} {ctx : List Byte} {sig : Signature}

theorem Prog.obeys_body (h : p.obeys sig = true) {f : Nat} {fn : Fn} (hf : p[f]? = some fn) :
    fn.body.obeys sig = true :=
  List.all_eq_true.mp h fn (List.mem_of_getElem? hf)

theorem result_obeys (h : p.obeys sig = true) (n : Nat) :
    (∀ d tm s r s', tm.obeys sig = true → eval p ctx n d tm s = some (r, s') → r.obeys sig) ∧
    (∀ d args s r s', argsObey sig args = true → evalArgs p ctx n d args s = some (r, s') → r.obeys sig) ∧
    (∀ d c s r s', c.obeys sig = true → evalCnd p ctx n d c s = some (r, s') → r.obeys sig) := by
  have body := fun f fn => Prog.obeys_body (f := f) (fn := fn) h
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ h <;> simp [eval, evalArgs, evalCnd] at h
  | succ n ih =>
    obtain ⟨it, ia, ic⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro d tm s r s' ht he
      cases tm with
      | loop c b =>
        simp only [Tm.obeys, Bool.and_eq_true] at ht
        have again : (Tm.loop c b).obeys sig = true := by simp only [Tm.obeys, Bool.and_eq_true]; exact ht
        simp only [eval] at he
        grind [Res.obeys, CndRes.obeys]
      | _ =>
        simp only [Tm.obeys, Bool.and_eq_true, beq_iff_eq] at ht
        simp only [eval] at he
        grind [Res.obeys, ArgRes.obeys, CndRes.obeys, args_length]
    · intro d args s r s' ht he
      cases args <;> simp only [argsObey, Bool.and_eq_true] at ht <;> simp only [evalArgs] at he <;>
        grind [Res.obeys, ArgRes.obeys]
    · intro d c s r s' ht he
      cases c <;> simp only [Cnd.obeys, Bool.and_eq_true] at ht <;> simp only [evalCnd] at he <;>
        grind [Res.obeys, CndRes.obeys]

/-- The interpreter only asks for calls that obey the signature. -/
theorem outcome_obeys (h : p.obeys sig = true) {main : Nat} {args answers : List Word} {fuel depth : Word}
    {n : Nat} {out : Outcome} (he : runFn p ctx main args answers fuel depth n = some out) :
    out.obeys sig := by
  unfold runFn at he
  split at he
  · cases he
  · rename_i fn hf
    split at he
    · split at he <;> first
        | (cases he; exact trivial)
        | (rename_i h₁; cases he; exact (result_obeys h n).1 _ _ _ _ _ (Prog.obeys_body h hf) h₁)
        | cases he
    · cases he

end

section
variable {E : Env} {p : Prog} {K : Nat} {sig : Signature}

theorem Trap.code_injective {t t' : Trap} (h : BitVec.ofNat 64 t.code = BitVec.ofNat 64 t'.code) :
    t = t' := by
  cases t <;> cases t' <;> first | rfl | (exact absurd h (by decide))

theorem Trap.code_ne {t : Trap} :
    BitVec.ofNat 64 t.code ≠ 0#64 ∧ BitVec.ofNat 64 t.code ≠ BitVec.ofNat 64 askCode := by
  cases t <;> decide

theorem Asked.unique {m : Mach} {ws ws' : List Word} (stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64)
    (block : K + blockWords ≤ E.slots) (h : Asked E K ws m) (h' : Asked E K ws' m)
    (length : ws.length = ws'.length) : ws = ws' := by
  obtain ⟨q, sp, hq, vals⟩ := h
  obtain ⟨q', sp', hq', vals'⟩ := h'
  have same : some q = some q' := by
    rw [← slot_addr stack (show q < E.slots by omega), ← slot_addr stack (show q' < E.slots by omega),
      ← sp, ← sp']
  cases Option.some.inj same
  apply List.ext_getElem length
  intro i hi hi'
  rw [← vals i _ (List.getElem?_eq_getElem hi), ← vals' i _ (List.getElem?_eq_getElem hi'), length]

theorem Reports.unique {m : Mach} {out out' : Outcome} (stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64)
    (block : K + blockWords ≤ E.slots) (h : Reports E K m out) (h' : Reports E K m out')
    (obeys : out.obeys sig) (obeys' : out'.obeys sig) : out = out' := by
  cases out <;> cases out' <;> simp only [Reports, Outcome.obeys] at h h' obeys obeys'
  · rw [← h.2.1, ← h.2.2, ← h'.2.1, ← h'.2.2]
  · exact absurd (h'.1.symm.trans h.1) Trap.code_ne.1
  · exact absurd (h'.1.symm.trans h.1) (by decide)
  · exact absurd (h.1.symm.trans h'.1) Trap.code_ne.1
  · rw [Trap.code_injective (h.1.symm.trans h'.1), ← h.2, ← h'.2]
  · exact absurd (h.1.symm.trans h'.1) Trap.code_ne.2
  · exact absurd (h.1.symm.trans h'.1) (by decide)
  · exact absurd (h'.1.symm.trans h.1) Trap.code_ne.2
  · obtain ⟨_, f, left, asked, _⟩ := h
    obtain ⟨_, f', left', asked', _⟩ := h'
    have same := f.symm.trans f'
    subst same
    rw [asked.unique stack block asked' (Option.some.inj (obeys.symm.trans obeys')), ← left, ← left']

/-- What the host reads after the final `ret` is the outcome of the interpreter and nothing
else, once the host knows the argument counts of its own functions. -/
theorem jit_reports_exactly {main : Nat} {fn : Fn} {args answers : List Word} {fuel depth : Word}
    {m : Mach} (wf : p.wf = true) (obeys : p.obeys sig = true)
    (h : HostCall E p K main fn args answers fuel depth m) :
    ∃ out m', (∃ n, runFn p E.ctx main args answers fuel depth n = some out) ∧ Reach E m m' ∧
      Returned E K out m m' ∧ ∀ other, other.obeys sig → Reports E K m' other → other = out := by
  obtain ⟨out, ⟨n, he⟩, _, m', reach, returned⟩ := jit_correct wf h
  have stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64 := Nat.le_trans h.stack (by decide)
  exact ⟨out, m', ⟨n, he⟩, reach, returned, fun _ hf hr =>
    Reports.unique stack h.block hr returned.reports hf (outcome_obeys obeys he)⟩

end

end BloodJit
