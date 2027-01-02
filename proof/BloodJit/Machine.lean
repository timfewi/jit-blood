import BloodJit.Layout

/-!
# Relating interpreter states and machine states
-/

namespace BloodJit

/-- A branch to `pos` ends at the code for the trap `t`, either at once or through a stub that only
changes `rcx`. -/
def SiteAt (E : Env) (t : Trap) (pos : Nat) : Prop :=
  pos < 2 ^ 31 ∧ (pos = trapPos t ∨
    ∃ w is, At E pos (.movImm .rcx w :: .jmp (rel (trapPos t) (pos + 15)) :: is))

/-- Facts about the code image and memory regions that never change during a run.
`K` is the stack slot of the control block. -/
structure Global (E : Env) (p : Prog) (K : Nat) : Prop where
  small : E.code.length < 2 ^ 31
  fnAt : ∀ (f : Nat) (fn : Fn), p[f]? = some fn → At E (fnPos p f) (fn.code (fnPos p) (sitePos p) (fnPos p f))
  siteAt : ∀ (t : Trap) (pos : Nat), SiteAt E t (sitePos p t pos)
  fnFit : ∀ (f : Nat) (fn : Fn), p[f]? = some fn →
    fn.arity ≤ fn.locals ∧ fn.arity < 2 ^ 20 ∧ fn.frame < 2 ^ 20 ∧ fn.frame ≤ p.frame
  finishAt : At E finishPos finishCode
  suspendAt : At E suspendPos suspendCode
  resumeAt : At E resumePos resumeCode
  stack : E.stackBase + 8 * E.slots ≤ 2 ^ 64
  block : K + blockWords ≤ E.slots
  ctxFit : E.ctxBase.toNat + E.ctx.length < 2 ^ 64

/-- One activation: arity `A`, `L` locals, `rbp` at slot `b`, at most `T` words below `rbp`,
epilogue `ep` and remaining depth `d`. -/
structure Frame where
  A : Nat
  L : Nat
  b : Nat
  T : Nat
  ep : Nat
  d : Word

def Frame.slot (fr : Frame) (i : Nat) : Nat := slotIdx fr.A fr.b i

def Frame.labels (p : Prog) (fr : Frame) : Labels :=
  { arity := fr.A, fnAt := fnPos p, trapAt := sitePos p, epilogue := fr.ep }

structure Frame.Ok (p : Prog) (K : Nat) (fr : Frame) : Prop where
  arity : fr.A ≤ fr.L
  arity20 : fr.A < 2 ^ 20
  temps20 : fr.T < 2 ^ 20
  locals : fr.L - fr.A ≤ fr.T
  top : fr.b + 2 + fr.A ≤ K
  room : fr.T + p.frame * fr.d.toNat ≤ fr.b
  ep : fr.ep < 2 ^ 31

/-- The registers a C function has to preserve, in the order of their slots in the control block. -/
def calleeSaved : List Reg := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Two byte ranges without a common address. -/
def Apart (a aLength b bLength : Nat) : Prop := a + aLength ≤ b ∨ b + bLength ≤ a

/-- All eight bytes of the host's return address lie outside the region the code writes to and
outside the context and the code, which the host's own call must not change either. -/
def Env.Away (E : Env) (rsp : Word) : Prop :=
  Apart E.stackBase (8 * E.slots) rsp.toNat 8 ∧ Apart E.ctxBase.toNat E.ctx.length rsp.toNat 8 ∧
    Apart E.codeBase.toNat E.code.length rsp.toNat 8

/-- So the `ret` that leaves the code has no next step in the model of the processor. -/
theorem Env.Away.no_slot {E : Env} {rsp : Word} (h : E.Away rsp) : E.slot? rsp = none := by
  simp only [Env.slot?]
  rw [ite_eq_right]
  rintro ⟨h1, h2, h3⟩
  rcases h.1 with h | h <;> omega

/-- What the control block holds while the code runs, and what the host has promised for its
next replies: `rdi` points to the control block, and its return address is out of reach. -/
structure Session (E : Env) (K : Nat) (m : Mach) : Prop where
  saved : ∀ i r, calleeSaved[i]? = some r → m.mem (K + i) = m.entry r
  ctxPtr : m.mem (K + 7) = E.ctxBase
  ctxLen : m.mem (K + 8) = BitVec.ofNat 64 E.ctx.length
  away : E.Away (m.entry .rsp)
  replies : ∀ r, r ∈ m.replies → r.regs .rdi = E.addr K ∧ E.Away (r.regs .rsp)

theorem Session.same {E : Env} {K : Nat} {m m' : Mach} (h : Session E K m)
    (mem : ∀ k, K ≤ k → k < K + 9 → m'.mem k = m.mem k) (entry : m'.entry = m.entry)
    (replies : m'.replies = m.replies) : Session E K m' where
  saved := fun i r hi => by
    have : i < 7 := (List.getElem?_eq_some_iff.mp hi).1
    rw [mem _ (by omega) (by omega), entry, h.saved i r hi]
  ctxPtr := by rw [mem _ (by omega) (by omega), h.ctxPtr]
  ctxLen := by rw [mem _ (by omega) (by omega), h.ctxLen]
  away := by rw [entry]; exact h.away
  replies := by rw [replies]; exact h.replies

structure Rel (E : Env) (K : Nat) (fr : Frame) (s : St) (m : Mach) : Prop where
  rbx : m.regs .rbx = s.fuel
  rbp : m.regs .rbp = E.addr fr.b
  r12 : m.regs .r12 = E.ctxBase
  r13 : m.regs .r13 = BitVec.ofNat 64 E.ctx.length
  r14 : m.regs .r14 = fr.d
  r15 : m.regs .r15 = E.addr K
  len : s.locals.length = fr.L
  slots : ∀ i w, s.locals[i]? = some w → m.mem (fr.slot i) = w
  session : Session E K m
  answers : m.replies.map Reply.value = s.answers

/-- The machine is at `pos` with `t` words between `rbp` and `rsp`. -/
structure Here (E : Env) (K : Nat) (fr : Frame) (t pos : Nat) (s : St) (m : Mach) : Prop where
  rel : Rel E K fr s m
  rsp : m.regs .rsp = E.addr (fr.b - t)
  pc : m.pc = pos

/-- Everything at or above the stack pointer survives, except the frame's own locals and the
control block, whose contents `Session` describes. -/
def Keep (K : Nat) (fr : Frame) (t : Nat) (m m' : Mach) : Prop :=
  ∀ k, fr.b - t ≤ k → (k < K ∨ K + blockWords ≤ k) → (∀ i, i < fr.L → k ≠ fr.slot i) →
    m'.mem k = m.mem k

/-- The arguments of a host call, the last one right above the slot in the control block. -/
def Asked (E : Env) (K : Nat) (ws : List Word) (m : Mach) : Prop :=
  ∃ q, m.mem (K + 13) = E.addr q ∧ q + ws.length < K ∧
    ∀ i w, ws[i]? = some w → m.mem (q + (ws.length - i)) = w

/-- The program has stopped early and the machine is about to tell the host why.

A request says nothing about how the program continues, because the simulation with one more
answer covers that. By `Reach.await` the run with more replies passes through this very state,
and `jit_resumes` states the consequence for a whole call. -/
def HaltAt (E : Env) (K : Nat) (h : Halt) (fuel : Word) (m : Mach) : Prop :=
  (m.regs .r15 = E.addr K ∧ m.regs .rbx = fuel ∧ Session E K m) ∧
  match h with
  | .trap t => m.pc = trapPos t
  | .ask f ws => m.pc = finishPos ∧ m.regs .rax = BitVec.ofNat 64 askCode ∧ m.mem (K + 12) = f ∧
      Asked E K ws m ∧ m.replies = []

def Post (E : Env) (K : Nat) (fr : Frame) (t pos kb kc : Nat) (r : Res) (s : St) (m m' : Mach) : Prop :=
  Keep K fr t m m' ∧
  match r with
  | .val w => Here E K fr t pos s m' ∧ m'.regs .rax = w
  | .ret w => m'.pc = fr.ep ∧ m'.regs .rax = w ∧ Rel E K fr s m'
  | .brk => m'.pc = kb ∧ m'.regs .rax = 0#64 ∧ Rel E K fr s m'
  | .cont => m'.pc = kc ∧ m'.regs .rax = 0#64 ∧ Rel E K fr s m'
  | .halt h => HaltAt E K h s.fuel m'

theorem Keep.refl (K : Nat) (fr : Frame) (t : Nat) (m : Mach) : Keep K fr t m m :=
  fun _ _ _ _ => rfl

theorem Keep.of_mem {K : Nat} {fr : Frame} {t : Nat} {m m' : Mach} (h : m'.mem = m.mem) : Keep K fr t m m' :=
  fun _ _ _ _ => by rw [h]

theorem Keep.trans {K : Nat} {fr : Frame} {t t' : Nat} {m m₁ m' : Mach} (h : Keep K fr t m m₁)
    (h' : Keep K fr t' m₁ m') (ht : t ≤ t') : Keep K fr t m m' :=
  fun k hk hb hi => by rw [h' k (by omega) hb hi, h k hk hb hi]

/-- A non-value result does not depend on where the surrounding code continues. -/
theorem Post.abnormal {E K fr t t' pos pos' kb kc r s m m₁ m'} (h : Post E K fr t' pos kb kc r s m₁ m')
    (hr : ∀ w, r ≠ .val w) (hk : Keep K fr t m m₁) (ht : t ≤ t') :
    Post E K fr t pos' kb kc r s m m' := by
  refine ⟨hk.trans h.1 ht, ?_⟩
  have := h.2
  cases r with
  | val w => exact absurd rfl (hr w)
  | _ => exact this

theorem Post.before {E K fr t pos kb kc r s m m₁ m'} (h : Post E K fr t pos kb kc r s m₁ m')
    (hk : Keep K fr t m m₁) : Post E K fr t pos kb kc r s m m' :=
  ⟨hk.trans h.1 (Nat.le_refl t), h.2⟩

/-! ## Slot bounds -/

section
variable {E : Env} {p : Prog} {K : Nat} {fr : Frame}

theorem Frame.Ok.temp_le (ok : fr.Ok p K) : fr.T ≤ fr.b := by have := ok.room; omega

theorem Frame.Ok.slot_ge (ok : fr.Ok p K) {i t : Nat} (hi : i < fr.L) (ht : fr.L - fr.A ≤ t) :
    fr.b - t ≤ fr.slot i := by
  have := ok.temp_le; have := ok.locals
  unfold Frame.slot slotIdx; split <;> omega

theorem Frame.Ok.slot_lt (ok : fr.Ok p K) (i : Nat) : fr.slot i < K := by
  have := ok.top
  unfold Frame.slot slotIdx; split <;> omega

theorem Frame.Ok.slot_addr (ok : fr.Ok p K) {i : Nat} (hi : i < fr.L) :
    E.addr fr.b + (words (slotOff fr.A i)).signExtend 64 = E.addr (fr.slot i) := by
  have := ok.temp_le; have := ok.locals; have := ok.arity20; have := ok.temps20
  refine addr_offset (slotOff_idx (by omega)) ?_ ?_ <;> unfold slotOff <;> split <;> omega

theorem Frame.Ok.slot_inj (ok : fr.Ok p K) {i j : Nat} (hi : i < fr.L) (hj : j < fr.L)
    (h : fr.slot i = fr.slot j) : i = j := by
  have := ok.temp_le; have := ok.locals
  exact slotIdx_inj (by omega) (by omega) h

/-! ## Single steps -/

theorem Rel.same {s : St} {m m' : Mach} (h : Rel E K fr s m)
    (rbx : m'.regs .rbx = m.regs .rbx) (rbp : m'.regs .rbp = m.regs .rbp)
    (r12 : m'.regs .r12 = m.regs .r12) (r13 : m'.regs .r13 = m.regs .r13)
    (r14 : m'.regs .r14 = m.regs .r14) (r15 : m'.regs .r15 = m.regs .r15)
    (mem : ∀ i, i < fr.L → m'.mem (fr.slot i) = m.mem (fr.slot i))
    (block : ∀ k, K ≤ k → m'.mem k = m.mem k) (entry : m'.entry = m.entry)
    (replies : m'.replies = m.replies) : Rel E K fr s m' where
  rbx := by rw [rbx, h.rbx]
  rbp := by rw [rbp, h.rbp]
  r12 := by rw [r12, h.r12]
  r13 := by rw [r13, h.r13]
  r14 := by rw [r14, h.r14]
  r15 := by rw [r15, h.r15]
  len := h.len
  slots := fun i w hi => by
    have hl : i < fr.L := by rw [← h.len]; exact (List.getElem?_eq_some_iff.mp hi).1
    rw [mem i hl, h.slots i w hi]
  session := h.session.same (fun k hk _ => block k hk) entry replies
  answers := by rw [replies, h.answers]

theorem exec_host {i : Instr} {n : Nat} {m m' : Mach} (h : exec E i n m = some m') :
    m'.entry = m.entry ∧ m'.replies = m.replies := by
  have keep : ∀ (o : Option Nat) (f : Nat → Mach), o.map f = some m' →
      (∀ k, (f k).entry = m.entry ∧ (f k).replies = m.replies) →
      m'.entry = m.entry ∧ m'.replies = m.replies := by
    intro o f ho hf
    cases o with
    | none => cases ho
    | some k => cases ho; exact hf k
  cases i with
  | load d b disp => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | store b disp s => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | push r => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | pop r => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | ret => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | jmp rel => exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | loadCtx =>
    simp only [exec] at h
    cases hb : E.ctxByte? (m.regs .r12 + m.regs .rax) with
    | none => simp [hb] at h
    | some v => simp only [hb, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | setcc c =>
    simp only [exec] at h
    cases hc : c.holds m with
    | none => simp [hc] at h
    | some v => simp only [hc, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | jcc c rel =>
    simp only [exec] at h
    cases hc : c.holds m with
    | none => simp [hc] at h
    | some v =>
      cases v
      · simp only [hc, Option.bind_some, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h; exact ⟨rfl, rfl⟩
      · simp only [hc, Option.bind_some, ite_true] at h
        exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | call rel =>
    simp only [exec] at h
    cases hs : E.slot? (m.regs .rsp - 8#64) with
    | none => simp [hs] at h
    | some k =>
      simp only [hs, Option.bind_some] at h
      exact keep _ _ h fun _ => ⟨rfl, rfl⟩
  | div s =>
    simp only [exec] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | alu op d s =>
    simp only [exec, Option.some.injEq] at h; subst h
    cases op <;> exact ⟨rfl, rfl⟩
  | _ => simp only [exec, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩

/-- An instruction that only touches scratch registers and flags. -/
theorem Here.scratch {t pos : Nat} {s : St} {m m' : Mach} {i is} (h : Here E K fr t pos s m)
    (at_ : At E pos (i :: is)) (he : exec E i (pos + size i) m = some m')
    (pc : m'.pc = pos + size i) (mem : m'.mem = m.mem)
    (regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → m'.regs r = m.regs r) :
    Reach E m m' ∧ Here E K fr t (pos + size i) s m' :=
  ⟨.one at_ h.pc he,
    { rel := h.rel.same (regs _ (by decide) (by decide) (by decide)) (regs _ (by decide) (by decide) (by decide))
        (regs _ (by decide) (by decide) (by decide)) (regs _ (by decide) (by decide) (by decide))
        (regs _ (by decide) (by decide) (by decide)) (regs _ (by decide) (by decide) (by decide))
        (fun _ _ => by rw [mem]) (fun _ _ => by rw [mem]) (exec_host he).1 (exec_host he).2
      rsp := by rw [regs _ (by decide) (by decide) (by decide), h.rsp]
      pc }⟩

theorem set_other {m : Mach} {d r : Reg} {v : Word} (h : r ≠ d) : (m.set d v).regs r = m.regs r := by
  simp [Mach.set, h]

theorem Here.goto {t pos pos' : Nat} {s : St} {m : Mach} (h : Here E K fr t pos s m) :
    Here E K fr t pos' s (m.goto pos') :=
  ⟨h.rel.same rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl, h.rsp, rfl⟩

theorem jcc_taken {pos next target : Nat} {c : Cond} {m : Mach} {is}
    (at_ : At E pos (.jcc c (rel target next) :: is)) (small : E.code.length < 2 ^ 31)
    (hn : next = pos + 6) (hp : m.pc = pos) (hc : c.holds m = some true) (ht : target < 2 ^ 31) :
    Reach E m (m.goto target) := by
  have hb : pos + 6 ≤ E.code.length := at_.next
  refine .one at_ hp ?_
  subst hn
  simp [exec, size, hc, branch_rel ht (by omega : pos + 6 < 2 ^ 31)]

theorem jcc_skipped {pos : Nat} {r : BitVec 32} {c : Cond} {m : Mach} {is}
    (at_ : At E pos (.jcc c r :: is)) (hp : m.pc = pos) (hc : c.holds m = some false) :
    Reach E m (m.goto (pos + 6)) :=
  .one at_ hp (by simp [exec, size, hc])

theorem jmp_to {pos next target : Nat} {m : Mach} {is}
    (at_ : At E pos (.jmp (rel target next) :: is)) (small : E.code.length < 2 ^ 31)
    (hn : next = pos + 5) (hp : m.pc = pos) (ht : target < 2 ^ 31) :
    Reach E m (m.goto target) := by
  have hb : pos + 5 ≤ E.code.length := at_.next
  refine .one at_ hp ?_
  subst hn
  simp [exec, size, branch_rel ht (by omega : pos + 5 < 2 ^ 31)]

theorem trapPos_lt (t : Trap) : trapPos t < 2 ^ 31 := by cases t <;> decide

theorem run_push {t pos : Nat} {s : St} {m : Mach} {r : Reg} {is} (G : Global E p K) (ok : fr.Ok p K)
    (h : Here E K fr t pos s m) (at_ : At E pos (.push r :: is)) (hl : fr.L - fr.A ≤ t)
    (ht : t + 1 ≤ fr.T) :
    ∃ m', Reach E m m' ∧ Here E K fr (t + 1) (pos + 2) s m' ∧ m'.regs .rax = m.regs .rax ∧
      m'.mem (fr.b - (t + 1)) = m.regs r ∧ ∀ k, k ≠ fr.b - (t + 1) → m'.mem k = m.mem k := by
  have hT := ok.temp_le
  have hK := ok.top
  have hB := G.block
  have hr : m.regs .rsp - 8#64 = E.addr (fr.b - (t + 1)) := by
    rw [h.rsp, addr_pred (by omega)]; congr 1
  refine ⟨((m.write (fr.b - (t + 1)) (m.regs r)).set .rsp (E.addr (fr.b - (t + 1)))).goto (pos + 2),
    .one at_ h.pc ?_, ⟨h.rel.same rfl rfl rfl rfl rfl rfl ?_ ?_ rfl rfl, by simp [Mach.set, Mach.goto], rfl⟩, rfl, ?_, ?_⟩
  · simp only [exec, hr, slot_addr G.stack (show fr.b - (t + 1) < E.slots by omega), size, Option.map_some]
  · intro i hi
    have := ok.slot_ge hi hl
    have hne : fr.slot i ≠ fr.b - (t + 1) := by omega
    simp [Mach.set, Mach.goto, Mach.write, hne]
  · intro k hk
    have hne : k ≠ fr.b - (t + 1) := by omega
    simp [Mach.set, Mach.goto, Mach.write, hne]
  · simp [Mach.set, Mach.goto, Mach.write]
  · intro k hk
    simp [Mach.set, Mach.goto, Mach.write, hk]

/-- `mov rcx, rax; pop rax` after both operands were evaluated. -/
theorem run_operands {t pos : Nat} {s : St} {m : Mach} {is} (G : Global E p K) (ok : fr.Ok p K)
    (h : Here E K fr (t + 1) pos s m) (at_ : At E pos (.movRR .rcx .rax :: .pop .rax :: is))
    (ht : t + 1 ≤ fr.T) :
    ∃ m', Reach E m m' ∧ Here E K fr t (pos + 5) s m' ∧ m'.regs .rcx = m.regs .rax ∧
      m'.regs .rax = m.mem (fr.b - (t + 1)) ∧ m'.mem = m.mem := by
  have hT := ok.temp_le
  have hK := ok.top
  have hB := G.block
  have hs : E.slot? (m.regs .rsp) = some (fr.b - (t + 1)) := by
    rw [h.rsp]; exact slot_addr G.stack (by omega)
  have hr : m.regs .rsp + 8#64 = E.addr (fr.b - t) := by
    rw [h.rsp, addr_succ]; congr 1; omega
  let m₁ := (m.set .rcx (m.regs .rax)).goto (pos + 3)
  refine ⟨((m₁.set .rsp (E.addr (fr.b - t))).set .rax (m.mem (fr.b - (t + 1)))).goto (pos + 5),
    .trans (.one (m' := m₁) at_ h.pc rfl) (.one (at_.tail) rfl ?_),
    ⟨h.rel.same rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have h₁ : m₁.regs .rsp = m.regs .rsp := rfl
  simp only [exec, h₁, hs, hr, size, Option.map_some]
  rfl

end

end BloodJit
