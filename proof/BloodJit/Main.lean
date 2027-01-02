import BloodJit.Calls
import BloodJit.Total

/-!
# The main theorem

`jit_correct` speaks about the raw bytes returned by `assemble`. Started through
the C calling convention, they always reach the final `ret`. At that point the
control block holds the unique outcome of the interpreter, every callee-saved
register has its original value and no access has left the stack region or the
context. The outcome is a value, a trap or a request to the host. After a request
the host may answer and enter the code again. `jit_correct` holds for every list of
answers, so it covers every host that decides on its answers while the program runs.
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat}

theorem size_traps : sizeAll (allTraps.flatMap trapCode) = 203 := rfl

theorem size_enter (arity mainPos : Nat) : sizeAll (enterCode arity mainPos) = 109 := by
  simp only [enterCode, saveCode, List.cons_append, List.nil_append, sizeAll, size]

theorem size_fnCode (fnAt : Nat → Nat) (trapAt : Trap → Nat → Nat) (fn : Fn) (pos : Nat) :
    sizeAll (fn.code fnAt trapAt pos) = fn.len := by
  simp only [Fn.code, sizeAll_append, size_zeros, size_compile, sizeAll, size, Fn.len]

/-- The image of a suffix of the function table contains each function at its position. -/
theorem fns_at : ∀ (rest done : Prog), p = done ++ rest →
    At E (fnPos p done.length) (fnsCode (fnPos p) (sitePos p) rest (fnPos p done.length)) →
    ∀ (i : Nat) (fn : Fn), rest[i]? = some fn →
      At E (fnPos p (done.length + i)) (fn.code (fnPos p) (sitePos p) (fnPos p (done.length + i))) := by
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
    fnPos p done.length + sizeAll (fnsCode (fnPos p) (sitePos p) rest (fnPos p done.length)) =
      fnPos p p.length := by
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

theorem size_stubsCode (base : Nat) : ∀ (all : List Site) (i : Nat),
    sizeAll (stubsCode base all i) = 15 * all.length
  | [], _ => rfl
  | (_, t) :: rest, i => by
    simp only [stubsCode, stubCode, List.cons_append, List.nil_append, sizeAll, size, size_stubsCode base rest,
      List.length_cons]
    omega

/-- The stub with a number behind those in front of it. -/
theorem stub_at {base : Nat} : ∀ (all : List Site) (i : Nat), At E (base + 15 * i) (stubsCode base all i) →
    ∀ (j pos : Nat) (t : Trap), all[j]? = some (pos, t) →
      ∃ is, At E (base + 15 * (i + j)) (stubCode base (i + j) t ++ is)
  | [], _, _, _, _, _, h => by simp at h
  | (q, u) :: rest, i, at_, j, pos, t, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, at_⟩
    | succ j =>
      have at' : At E (base + 15 * i + 15) (stubsCode base rest (i + 1)) := at_.right
      have e : base + 15 * i + 15 = base + 15 * (i + 1) := by omega
      rw [e] at at'
      have := stub_at rest (i + 1) at' j pos t (by simpa using h)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-- The seven sections of the program image. -/
theorem sections {arity main : Nat} (h : At E 0 (programCode (fnPos p) (p.sites (fnPos p)) p main arity)) :
    At E 0 (enterCode arity (fnPos p main)) ∧ At E 109 finishCode ∧
      At E 173 (allTraps.flatMap trapCode) ∧ At E 376 suspendCode ∧ At E 419 resumeCode ∧
      At E 521 (fnsCode (fnPos p) (sitePos p) p 521) ∧
      At E (fnPos p p.length) (stubsCode (fnPos p p.length) (p.sites (fnPos p)).all.toList 0) := by
  have e₂ : sizeAll finishCode = 64 := rfl
  have e₄ : sizeAll suspendCode = 43 := rfl
  have e₅ : sizeAll resumeCode = 102 := rfl
  have h₁ := h.right
  rw [size_enter] at h₁
  have h₂ := h₁.right
  rw [e₂] at h₂
  have h₃ := h₂.right
  rw [size_traps] at h₃
  have h₄ := h₃.right
  rw [e₄] at h₄
  have h₅ := h₄.right
  rw [e₅] at h₅
  have h₆ : At E (173 + 203 + 43 + 102 + sizeAll (fnsCode (fnPos p) (sitePos p) p 521))
    (stubsCode (fnPos p p.length) (p.sites (fnPos p)).all.toList 0) := h₅.right
  have e₆ := size_fnsCode (p := p) p [] rfl
  simp only [List.length_nil] at e₆
  have e₇ : 173 + 203 + 43 + 102 + sizeAll (fnsCode (fnPos p) (sitePos p) p 521) = fnPos p p.length := e₆
  rw [e₇] at h₆
  exact ⟨h.left, h₁.left, h₂.left, h₃.left, h₄.left, h₅.left, h₆⟩

/-- Every branch to a trap ends at the code for this trap, whatever the search returns. -/
theorem site_at {arity main : Nat} (h : At E 0 (programCode (fnPos p) (p.sites (fnPos p)) p main arity))
    (small : fnPos p p.length + 15 * (p.sites (fnPos p)).all.size < 2 ^ 31) (t : Trap) (pos : Nat) :
    SiteAt E t (sitePos p t pos) := by
  have direct : SiteAt E t (trapPos t) := ⟨trapPos_lt t, .inl rfl⟩
  simp only [sitePos, Sites.trapAt]
  generalize (p.sites (fnPos p)).search pos 64 0 (p.sites (fnPos p)).all.size = i
  split
  · rename_i q other hi
    split
    · rename_i same
      obtain ⟨_, same⟩ := same
      subst same
      have lt : i < (p.sites (fnPos p)).all.size := (Array.getElem?_eq_some_iff.mp hi).1
      have at_ := stub_at (p.sites (fnPos p)).all.toList 0 (sections h).2.2.2.2.2.2 i q other (by simpa using hi)
      rw [Nat.zero_add] at at_
      obtain ⟨is, at_⟩ := at_
      refine ⟨?_, .inr ⟨_, is, at_⟩⟩
      show fnPos p p.length + 15 * i < 2 ^ 31
      omega
    · exact direct
  · exact direct

/-- User addresses end here. Below this bound every address is canonical with 48-bit and with
57-bit virtual addresses, so the processor accepts it. -/
def addressLimit : Nat := 2 ^ 47

/-- What the host sets up before calling the code. The host writes the context pointer, its
length, fuel and depth to the control block and the arguments below it. The model has no page
permissions. They are the host's duty as well: the stack is writable, the context and the
host's own stack are readable, the code is executable, and nothing else writes to them
during the call. The model has no shadow stack and no indirect branch tracking either. The
thread must run without both, because a trap or a request leaves nested calls without
returning from them, and the entry points do not start with `endbr64`.

`replies` are the answers the host is going to give and the registers with which it enters
the code after each of them. Every entry passes the control block in `rdi`. Between two
entries the host changes no slot of the stack region but the one for the answer, and it
leaves the code and the context as they are. The model has one `E` for all entries. -/
structure HostCall (E : Env) (p : Prog) (K main : Nat) (fn : Fn) (args answers : List Word)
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
  /-- The slot with the host's return address lies outside the stack region, the context and
  the code. -/
  returnFit : (m.regs .rsp).toNat + 8 ≤ addressLimit
  returnApart : E.Away (m.regs .rsp)
  pc : m.pc = 0
  rdi : m.regs .rdi = E.addr K
  ctxPtr : m.mem (K + 7) = E.ctxBase
  ctxLen : m.mem (K + 8) = BitVec.ofNat 64 E.ctx.length
  fuel : m.mem (K + 9) = fuel
  depth : m.mem (K + 10) = depth
  args : ∀ i w, args[i]? = some w → m.mem (K - 1 - i) = w
  entry_regs : m.entry = m.regs
  answers : m.replies.map Reply.value = answers
  resumed : ∀ r, r ∈ m.replies → r.regs .rdi = E.addr K ∧
    (r.regs .rsp).toNat + 8 ≤ addressLimit ∧ E.Away (r.regs .rsp)

/-- The control block reports an outcome. A request to the host names the function and points
to the arguments on the stack. -/
def Reports (E : Env) (K : Nat) (m : Mach) : Outcome → Prop
  | .value w left => m.mem (K + 11) = 0#64 ∧ m.mem (K + 12) = w ∧ m.mem (K + 9) = left
  | .trap t left => m.mem (K + 11) = BitVec.ofNat 64 t.code ∧ m.mem (K + 9) = left
  | .ask f ws left => m.mem (K + 11) = BitVec.ofNat 64 askCode ∧ m.mem (K + 12) = f ∧
      m.mem (K + 9) = left ∧ Asked E K ws m ∧ m.replies = []

/-- The machine stands at the `ret` that leaves the generated code, with the host's registers
restored. These are the registers of the host's most recent entry. By `HostCall.returnApart`
and `HostCall.resumed` the slot at the restored `rsp` is out of reach for the code, so this
`ret` pops the return address that the host's call pushed. -/
structure Returned (E : Env) (K : Nat) (out : Outcome) (m m' : Mach) : Prop where
  pc : m'.pc = exitPos
  atRet : decode (E.code.drop exitPos) = some (.ret, 1)
  saved : ∀ r, r ∈ calleeSaved → m'.regs r = m'.entry r
  reports : Reports E K m' out
  above : ∀ k, K + blockWords ≤ k → m'.mem k = m.mem k

theorem global_of_call {main : Nat} {fn : Fn} {args answers : List Word} {fuel depth : Word} {m : Mach}
    (h : HostCall E p K main fn args answers fuel depth m) :
    Global E p K ∧ At E 0 (programCode (fnPos p) (p.sites (fnPos p)) p main fn.arity) := by
  have hc := h.code
  simp only [assemble, assembleAt, h.entry] at hc
  split at hc
  · rename_i hfit
    have hcode := Option.some.inj hc
    simp only [Prog.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfit
    have at_ : At E 0 (programCode (fnPos p) (p.sites (fnPos p)) p main fn.arity) := ⟨[], by simp [hcode]⟩
    have atFns : At E (fnPos p 0) (fnsCode (fnPos p) (sitePos p) p (fnPos p 0)) := by
      exact (sections at_).2.2.2.2.2.1
    have small : fnPos p p.length + 15 * (p.sites (fnPos p)).all.size < 2 ^ 31 := hfit.2
    have stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64 := Nat.le_trans h.stack (by decide)
    have ctxFit : E.ctxBase.toNat + E.ctx.length < 2 ^ 64 := Nat.lt_of_le_of_lt h.ctxFit (by decide)
    refine ⟨{
      small := ?_, fnAt := ?_, siteAt := site_at at_ small, fnFit := ?_, stack := stack, block := h.block, ctxFit := ctxFit
      finishAt := (sections at_).2.1, suspendAt := (sections at_).2.2.2.1
      resumeAt := (sections at_).2.2.2.2.1 }, at_⟩
    · have hsize := size_fnsCode (p := p) p [] rfl
      simp only [List.length_nil] at hsize
      have : E.code.length = fnPos p 0 + sizeAll (fnsCode (fnPos p) (sitePos p) p (fnPos p 0)) +
          15 * (p.sites (fnPos p)).all.size := by
        rw [← hcode, encodeAll_length]
        simp only [programCode, sizeAll_append, size_traps, size_stubsCode, Array.length_toList]
        have e2 : sizeAll finishCode = 64 := rfl
        have e3 : fnPos p 0 = 521 := rfl
        have e4 : fnBase = 521 := rfl
        have e5 : sizeAll suspendCode = 43 := rfl
        have e6 : sizeAll resumeCode = 102 := rfl
        rw [size_enter, e2, e3, e4, e5, e6]; simp only [sitePos]; omega
      omega
    · intro f g hg
      have := fns_at (E := E) p [] rfl atFns f g hg
      simpa using this
    · intro f g hg
      have hmem := List.mem_of_getElem? hg
      have := hfit.1 g hmem
      exact ⟨this.1.1, this.1.2, this.2, frame_le hmem⟩
  · cases hc

theorem trap_at {arity main : Nat}
    (at_ : At E 0 (programCode (fnPos p) (p.sites (fnPos p)) p main arity)) (t : Trap) :
    ∃ is, At E (trapPos t) (trapCode t ++ is) := by
  have a₀ : At E 173 (trapCode .overflow ++ _) := (sections at_).2.2.1
  have a₁ : At E 202 (trapCode .divZero ++ _) := a₀.right
  have a₂ : At E 231 (trapCode .shift ++ _) := a₁.right
  have a₃ : At E 260 (trapCode .bounds ++ _) := a₂.right
  have a₄ : At E 289 (trapCode .fuel ++ _) := a₃.right
  have a₅ : At E 318 (trapCode .depth ++ _) := a₄.right
  have a₆ : At E 347 (trapCode .contract ++ _) := a₅.right
  cases t
  · exact ⟨_, a₀⟩
  · exact ⟨_, a₁⟩
  · exact ⟨_, a₂⟩
  · exact ⟨_, a₃⟩
  · exact ⟨_, a₄⟩
  · exact ⟨_, a₅⟩
  · exact ⟨_, a₆⟩

/-- Forward simulation from the host call to the final `ret`. -/
theorem compiler_correct {main : Nat} {fn : Fn} {args answers : List Word} {fuel depth : Word} {m : Mach}
    {n : Nat} {out : Outcome} (h : HostCall E p K main fn args answers fuel depth m)
    (he : runFn p E.ctx main args answers fuel depth n = some out) :
    ∃ m', Reach E m m' ∧ Returned E K out m m' := by
  obtain ⟨G, at_⟩ := global_of_call h
  have hB := G.block
  simp only [blockWords] at hB
  have hroom := h.room
  rw [Nat.mul_add, Nat.mul_one] at hroom
  obtain ⟨hAL, hA20, hF20, hFle⟩ := G.fnFit main fn h.entry
  have hfr2 : 2 ≤ fn.frame := by simp only [Fn.frame]; omega
  have hsmall := G.small
  have a₀ : At E 0 (saveCode ++ _) := (sections at_).1
  obtain ⟨m₁, r₁, pc₁, session₁, rdi₁, r12₁, r13₁, rbx₁, r14₁, r15₁, mem₁, replies₁⟩ :=
    run_save G a₀ h.pc h.rdi h.entry_regs h.ctxPtr h.ctxLen h.returnApart
      (fun r hr => ⟨(h.resumed r hr).1, (h.resumed r hr).2.2⟩)
  have a₁ : At E 80 [_, _, _, _] := a₀.right
  have a₂ : At E 87 _ := a₁.tail
  have a₃ : At E 92 _ := a₂.tail
  have a₄ : At E 99 _ := a₃.tail
  let q₁ := (m₁.set .rsp (E.addr (K - fn.arity))).goto 87
  have s₁ : Reach E m₁ q₁ := .one a₁ pc₁ (by
    have e : E.addr K + (words (-(fn.arity : Int))).signExtend 64 = E.addr (K - fn.arity) :=
      addr_offset (by omega) (by omega) (by omega)
    simp only [exec, Base.reg, rdi₁, e, size]; rfl)
  let k := K - fn.arity - 1
  have hfb : fnPos p main < 2 ^ 31 := by
    have := (G.fnAt main fn h.entry).next (i := .push .rbp); omega
  let q₂ := ((q₁.write k (E.codeBase + BitVec.ofNat 64 92)).set .rsp (E.addr k)).goto (fnPos p main)
  have s₂ : Reach E q₁ q₂ := .one a₂ rfl (by
    have e : q₁.regs .rsp - 8#64 = E.addr k := by
      show E.addr (K - fn.arity) - 8#64 = _
      rw [addr_pred (by omega)]
    simp only [exec, e, slot_addr G.stack (show k < E.slots by simp only [k]; omega), size, Option.bind_some,
      branch_rel hfb (show 87 + 5 < 2 ^ 31 by omega), Option.map_some]; rfl)
  have mem₂ : ∀ j, j ≠ k → q₂.mem j = m₁.mem j := by
    intro j hj
    simp [q₂, q₁, Mach.write, Mach.set, Mach.goto, hj]
  have enter := r₁.trans (s₁.trans s₂)
  simp only [runFn, h.entry, h.arity, ite_true] at he
  cases hx : eval p E.ctx n depth fn.body (fn.enter args fuel answers) with
  | none => simp [hx] at he
  | some q =>
    obtain ⟨r, s'⟩ := q
    obtain ⟨m₃, r₃, upper₃, post₃⟩ := sim_fn G (simulation G n).1 main fn depth args fuel answers r s' k q₂
      h.entry h.arity hx (by simp only [k]; omega) (by simp only [k]; omega) rfl rfl
      (by show m₁.regs .rbx = _; rw [rbx₁, h.fuel])
      (by show m₁.regs .r14 = _; rw [r14₁, h.depth]) r12₁ r13₁ r15₁
      (by
        intro i w hi
        have hi' := (List.getElem?_eq_some_iff.mp hi).1
        have ha := h.arity
        have e : k + 1 + (fn.arity - 1 - i) = K - 1 - i := by simp only [k]; omega
        rw [e, mem₂ _ (by simp only [k]; omega), mem₁ _ (by omega)]
        exact h.args i w hi)
      (session₁.same (fun j hj _ => mem₂ j (by simp only [k]; omega)) rfl rfl)
      (by show m₁.replies.map Reply.value = _; rw [replies₁, h.answers])
    have above₃ : ∀ j, K + blockWords ≤ j → m₃.mem j = m.mem j := by
      intro j hj
      have hj' := hj
      simp only [blockWords] at hj'
      rw [upper₃ j (by simp only [k]; omega) (.inr hj), mem₂ j (by simp only [k]; omega), mem₁ j (by omega)]
    have finish : ∀ {u : Mach} {left : Word}, Reach E m₃ u → u.pc = finishPos → u.regs .r15 = E.addr K →
        u.regs .rbx = left → Session E K u → (∀ j, K + blockWords ≤ j → u.mem j = m₃.mem j) →
        ∃ m', Reach E m m' ∧ (m'.pc = exitPos ∧ decode (E.code.drop exitPos) = some (.ret, 1)) ∧
          (∀ r, r ∈ calleeSaved → m'.regs r = m'.entry r) ∧ m'.mem (K + 11) = u.regs .rax ∧
          m'.mem (K + 9) = left ∧ (∀ j, j ≠ K + 11 → j ≠ K + 9 → m'.mem j = u.mem j) ∧
          m'.replies = u.replies ∧ ∀ j, K + blockWords ≤ j → m'.mem j = m.mem j := by
      intro u left hu pc r15 rbx session keep
      obtain ⟨m', r', ret', saved', status', left', rest', entry', replies'⟩ := run_finish G pc r15 rbx session
      refine ⟨m', enter.trans (r₃.trans (hu.trans r')), ret', fun r hr => by rw [saved' r hr, entry'],
        status', left', rest', replies', fun j hj => ?_⟩
      have hj' := hj
      simp only [blockWords] at hj'
      rw [rest' j (by omega) (by omega), keep j hj, above₃ j hj]
    by_cases ht : ∃ h, r = .halt h
    · obtain ⟨why, rfl⟩ := ht
      simp only [hx] at he
      obtain ⟨⟨r15₃, rbx₃, session₃⟩, post₃⟩ := post₃
      cases why with
      | trap tr =>
        simp only [Option.some.injEq] at he
        subst he
        obtain ⟨is, b₀⟩ := trap_at at_ tr
        have b₁ : At E (trapPos tr + 7) _ := b₀.tail
        have b₂ : At E (trapPos tr + 14) _ := b₁.tail
        have b₃ : At E (trapPos tr + 24) _ := b₂.tail
        let u₁ := (m₃.write (K + 13) (m₃.regs .rcx)).goto (trapPos tr + 7)
        let u₂ := (u₁.write (K + 14) (m₃.regs .rbp)).goto (trapPos tr + 14)
        let u₃ := (u₂.set .rax (BitVec.ofNat 64 tr.code)).goto (trapPos tr + 24)
        have t₁ : Reach E m₃ u₁ := run_store G (b := .r15) (i := 13) (by decide) post₃ r15₃ b₀
        have t₂ : Reach E u₁ u₂ := run_store G (q := u₁) (b := .r15) (i := 14) (by decide) rfl r15₃ b₁
        have t₃ : Reach E u₂ u₃ := .one b₂ rfl rfl
        have t₄ := jmp_to (m := u₃) b₃ G.small rfl rfl (show finishPos < 2 ^ 31 by decide)
        have low : ∀ j, j ≠ K + 13 → j ≠ K + 14 → u₃.mem j = m₃.mem j := by
          intro j h13 h14
          simp [u₃, u₂, u₁, Mach.write, Mach.set, Mach.goto, h13, h14]
        obtain ⟨m', r', ret', saved', status', left', _, _, above'⟩ :=
          finish (u := u₃.goto finishPos) (left := s'.fuel) (t₁.trans (t₂.trans (t₃.trans t₄))) rfl r15₃ rbx₃
            (session₃.same (fun j _ _ => low j (by omega) (by omega)) rfl rfl)
            (fun j hj => by simp only [blockWords] at hj; exact low j (by omega) (by omega))
        exact ⟨m', r', ret'.1, ret'.2, saved', ⟨status', left'⟩, above'⟩
      | ask f ws =>
        simp only [Option.some.injEq] at he
        subst he
        obtain ⟨pc₃, rax₃, fn₃, ⟨q, base, below, vals⟩, none₃⟩ := post₃
        obtain ⟨m', r', ret', saved', status', left', rest', replies', above'⟩ :=
          finish (left := s'.fuel) (.refl m₃) pc₃ r15₃ rbx₃ session₃ (fun _ _ => rfl)
        refine ⟨m', r', ret'.1, ret'.2, saved', ⟨by rw [status', rax₃], ?_, left', ⟨q, ?_, below, ?_⟩, ?_⟩, above'⟩
        · rw [rest' _ (by omega) (by omega), fn₃]
        · rw [rest' _ (by omega) (by omega), base]
        · intro i w hi
          have hi' := (List.getElem?_eq_some_iff.mp hi).1
          rw [rest' _ (by omega) (by omega)]
          exact vals i w hi
        · rw [replies', none₃]
    · have hh : r.halted = none := by
        cases r with
        | halt why => exact absurd ⟨why, rfl⟩ ht
        | _ => rfl
      have hout : out = .value r.returned s'.fuel := by
        cases r with
        | halt why => exact absurd ⟨why, rfl⟩ ht
        | _ => simp_all [Res.returned]
      subst hout
      rw [hh] at post₃
      obtain ⟨pc₃, rax₃, _, _, rbx₃, _, _, _, r15₃, session₃, _⟩ := post₃
      have hret : q₂.mem k = E.codeBase + BitVec.ofNat 64 92 := by simp [q₂, Mach.write, Mach.set, Mach.goto]
      rw [hret, return_address E.codeBase (by decide)] at pc₃
      let u₁ := (m₃.write (K + 12) (m₃.regs .rax)).goto 99
      have t₁ : Reach E m₃ u₁ := run_store G (b := .r15) (i := 12) (by decide) pc₃ r15₃ a₃
      let u₂ := (u₁.set .rax 0#64).goto 109
      have t₂ : Reach E u₁ u₂ := .one a₄ rfl rfl
      have low : ∀ j, j ≠ K + 12 → u₂.mem j = m₃.mem j := by
        intro j hj; simp [u₂, u₁, Mach.write, Mach.set, Mach.goto, hj]
      obtain ⟨m', r', ret', saved', status', left', rest', _, above'⟩ :=
        finish (u := u₂) (left := s'.fuel) (t₁.trans t₂) rfl r15₃ rbx₃
          (session₃.same (fun j _ _ => low j (by omega)) rfl rfl)
          (fun j hj => by simp only [blockWords] at hj; exact low j (by omega))
      refine ⟨m', r', ret'.1, ret'.2, saved', ⟨status', ?_, left'⟩, above'⟩
      rw [rest' _ (by omega) (by omega)]
      show u₁.mem (K + 12) = _
      rw [← rax₃]
      simp [u₁, Mach.write, Mach.goto]

/-- **Correctness, termination and containment of the generated machine code.**

For every well-formed program, every input and every list of answers there is exactly one
interpreter outcome, and the bytes from `assemble` run from the host call to the final `ret`
without a fault and report that outcome. A fault would be any access outside the stack region and the context,
any undecodable instruction or any branch on an undefined flag. -/
theorem jit_correct {main : Nat} {fn : Fn} {args answers : List Word} {fuel depth : Word} {m : Mach}
    (wf : p.wf = true) (h : HostCall E p K main fn args answers fuel depth m) :
    ∃ out, (∃ n, runFn p E.ctx main args answers fuel depth n = some out) ∧
      (∀ n other, runFn p E.ctx main args answers fuel depth n = some other → other = out) ∧
      ∃ m', Reach E m m' ∧ Returned E K out m m' := by
  obtain ⟨n, out, he⟩ := runFn_total (ctx := E.ctx) wf h.entry args answers h.arity fuel depth
  exact ⟨out, ⟨n, he⟩, fun n' other ho => runFn_unique ho he, compiler_correct h he⟩

/-- The premises of `jit_correct` are satisfiable for every assembled program, input and list of
answers, given enough stack. -/
theorem host_call_exists {main : Nat} {fn : Fn} {args answers : List Word} {ctx code : List Byte}
    {fuel depth : Word} (hcode : assemble p main = some code) (entry : p[main]? = some fn)
    (arity : args.length = fn.arity) (room : fn.arity + p.frame * (depth.toNat + 1) ≤ K)
    (small : 8 * (code.length + 1) + 8 * (K + blockWords) + ctx.length ≤ addressLimit) :
    ∃ E m, E.ctx = ctx ∧ HostCall E p K main fn args answers fuel depth m := by
  let E : Env := {
    code := code, codeBase := 8#64, stackBase := 8 * (code.length + 1), slots := K + blockWords
    ctxBase := BitVec.ofNat 64 (8 * (code.length + 1) + 8 * (K + blockWords)), ctx := ctx }
  have codeBase : E.codeBase.toNat = 8 := rfl
  have ctxBase : E.ctxBase.toNat = 8 * (code.length + 1) + 8 * (K + blockWords) := by
    simp only [E, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [addressLimit] at small; omega)
  have away : E.Away 0#64 :=
    ⟨.inr (by show 0 + 8 ≤ 8 * (code.length + 1); omega), .inr (by rw [ctxBase]; show 0 + 8 ≤ _; omega),
      .inr (by rw [codeBase]; show 0 + 8 ≤ 8; omega)⟩
  let regs : Reg → Word := fun r => if r = .rdi then E.addr K else 0#64
  let m : Mach := {
    pc := 0, regs := regs, cf := none, zf := none, entry := regs
    replies := answers.map fun w => { value := w, regs := regs }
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
    returnApart := away
    pc := rfl, rdi := rfl
    ctxPtr := by simp [m]
    ctxLen := by simp [m, E]
    fuel := by simp [m]
    depth := by simp [m]
    entry_regs := rfl
    answers := by simp [m, Function.comp_def]
    resumed := ?_
    args := ?_ }⟩
  · intro i w hi
    have hlt : i < args.length := by
      obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hi
      exact h
    have back : K - 1 - (K - 1 - i) = i := by omega
    simp only [m]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), back, hi]
    rfl
  · intro r hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, by show 0 + 8 ≤ 2 ^ 47; omega, away⟩

/-! ## A waiting program continues -/

theorem HostCall.unanswered {main : Nat} {fn : Fn} {args : List Word} {fuel depth : Word} {m : Mach}
    {asked more : List Reply}
    (h : HostCall E p K main fn args ((asked ++ more).map Reply.value) fuel depth (m.await more))
    (replies : m.replies = asked) :
    HostCall E p K main fn args (asked.map Reply.value) fuel depth m :=
  { h with
    answers := by rw [replies]
    resumed := fun r hr => h.resumed r (List.mem_append_left more hr) }

/-- A run whose answers are used up and the run with more answers go through the same states.
The state in which the program waits is therefore the state from which it continues, and an
answer cannot change what the program did before. -/
theorem jit_resumes {main : Nat} {fn : Fn} {args : List Word} {fuel depth : Word} {m : Mach}
    {asked more : List Reply} (wf : p.wf = true) (replies : m.replies = asked)
    (h : HostCall E p K main fn args ((asked ++ more).map Reply.value) fuel depth (m.await more)) :
    ∃ out, (∃ n, runFn p E.ctx main args (asked.map Reply.value) fuel depth n = some out) ∧
      ∃ m', Returned E K out m m' ∧ Reach E (m.await more) (m'.await more) := by
  obtain ⟨out, he, _, m', reach, ret⟩ := jit_correct wf (h.unanswered replies)
  exact ⟨out, he, m', ret, reach.await more⟩

end

end BloodJit
