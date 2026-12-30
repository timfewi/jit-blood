import BloodJit.Layout

/-!
# Relating interpreter states and machine states
-/

namespace BloodJit

/-- Facts about the code image and memory regions that never change during a run.
`K` is the stack slot of the control block. -/
structure Global (E : Env) (p : Prog) (K : Nat) : Prop where
  small : E.code.length < 2 ^ 31
  fnAt : ∀ (f : Nat) (fn : Fn), p[f]? = some fn → At E (fnPos p f) (fn.code (fnPos p) trapPos (fnPos p f))
  fnFit : ∀ (f : Nat) (fn : Fn), p[f]? = some fn →
    fn.arity ≤ fn.locals ∧ fn.arity < 2 ^ 20 ∧ fn.frame < 2 ^ 20 ∧ fn.frame ≤ p.frame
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
  { arity := fr.A, fnAt := fnPos p, trapAt := trapPos, epilogue := fr.ep }

structure Frame.Ok (p : Prog) (K : Nat) (fr : Frame) : Prop where
  arity : fr.A ≤ fr.L
  arity20 : fr.A < 2 ^ 20
  temps20 : fr.T < 2 ^ 20
  locals : fr.L - fr.A ≤ fr.T
  top : fr.b + 2 + fr.A ≤ K
  room : fr.T + p.frame * fr.d.toNat ≤ fr.b
  ep : fr.ep < 2 ^ 31

structure Rel (E : Env) (K : Nat) (fr : Frame) (s : St) (m : Mach) : Prop where
  rbx : m.regs .rbx = s.fuel
  rbp : m.regs .rbp = E.addr fr.b
  r12 : m.regs .r12 = E.ctxBase
  r13 : m.regs .r13 = BitVec.ofNat 64 E.ctx.length
  r14 : m.regs .r14 = fr.d
  r15 : m.regs .r15 = E.addr K
  len : s.locals.length = fr.L
  slots : ∀ i w, s.locals[i]? = some w → m.mem (fr.slot i) = w

/-- The machine is at `pos` with `t` words between `rbp` and `rsp`. -/
structure Here (E : Env) (K : Nat) (fr : Frame) (t pos : Nat) (s : St) (m : Mach) : Prop where
  rel : Rel E K fr s m
  rsp : m.regs .rsp = E.addr (fr.b - t)
  pc : m.pc = pos

/-- Everything at or above the stack pointer survives, except the frame's own locals. -/
def Keep (fr : Frame) (t : Nat) (m m' : Mach) : Prop :=
  ∀ k, fr.b - t ≤ k → (∀ i, i < fr.L → k ≠ fr.slot i) → m'.mem k = m.mem k

def Post (E : Env) (K : Nat) (fr : Frame) (t pos kb kc : Nat) (r : Res) (s : St) (m m' : Mach) : Prop :=
  Keep fr t m m' ∧
  match r with
  | .val w => Here E K fr t pos s m' ∧ m'.regs .rax = w
  | .ret w => m'.pc = fr.ep ∧ m'.regs .rax = w ∧ Rel E K fr s m'
  | .brk => m'.pc = kb ∧ m'.regs .rax = 0#64 ∧ Rel E K fr s m'
  | .cont => m'.pc = kc ∧ m'.regs .rax = 0#64 ∧ Rel E K fr s m'
  | .trap tr => m'.pc = trapPos tr ∧ m'.regs .r15 = E.addr K ∧ m'.regs .rbx = s.fuel

theorem Keep.refl (fr : Frame) (t : Nat) (m : Mach) : Keep fr t m m := fun _ _ _ => rfl

theorem Keep.of_mem {fr : Frame} {t : Nat} {m m' : Mach} (h : m'.mem = m.mem) : Keep fr t m m' :=
  fun _ _ _ => by rw [h]

theorem Keep.trans {fr : Frame} {t t' : Nat} {m m₁ m' : Mach} (h : Keep fr t m m₁)
    (h' : Keep fr t' m₁ m') (ht : t ≤ t') : Keep fr t m m' :=
  fun k hk hi => by rw [h' k (by omega) hi, h k hk hi]

/-- A non-value result does not depend on where the surrounding code continues. -/
theorem Post.abnormal {E K fr t t' pos pos' kb kc r s m m₁ m'} (h : Post E K fr t' pos kb kc r s m₁ m')
    (hr : ∀ w, r ≠ .val w) (hk : Keep fr t m m₁) (ht : t ≤ t') :
    Post E K fr t pos' kb kc r s m m' := by
  refine ⟨hk.trans h.1 ht, ?_⟩
  have := h.2
  cases r with
  | val w => exact absurd rfl (hr w)
  | _ => exact this

theorem Post.before {E K fr t pos kb kc r s m m₁ m'} (h : Post E K fr t pos kb kc r s m₁ m')
    (hk : Keep fr t m m₁) : Post E K fr t pos kb kc r s m m' :=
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
    (mem : ∀ i, i < fr.L → m'.mem (fr.slot i) = m.mem (fr.slot i)) : Rel E K fr s m' where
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
        (fun _ _ => by rw [mem])
      rsp := by rw [regs _ (by decide) (by decide) (by decide), h.rsp]
      pc }⟩

theorem set_other {m : Mach} {d r : Reg} {v : Word} (h : r ≠ d) : (m.set d v).regs r = m.regs r := by
  simp [Mach.set, h]

theorem Here.goto {t pos pos' : Nat} {s : St} {m : Mach} (h : Here E K fr t pos s m) :
    Here E K fr t pos' s (m.goto pos') :=
  ⟨h.rel.same rfl rfl rfl rfl rfl rfl (fun _ _ => rfl), h.rsp, rfl⟩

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
    .one at_ h.pc ?_, ⟨h.rel.same rfl rfl rfl rfl rfl rfl ?_, by simp [Mach.set, Mach.goto], rfl⟩, rfl, ?_, ?_⟩
  · simp only [exec, hr, slot_addr G.stack (show fr.b - (t + 1) < E.slots by omega), size, Option.map_some]
  · intro i hi
    have := ok.slot_ge hi hl
    have hne : fr.slot i ≠ fr.b - (t + 1) := by omega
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
    ⟨h.rel.same rfl rfl rfl rfl rfl rfl (fun _ _ => rfl), rfl, rfl⟩, rfl, rfl, rfl⟩
  have h₁ : m₁.regs .rsp = m.regs .rsp := rfl
  simp only [exec, h₁, hs, hr, size, Option.map_some]
  rfl

end

end BloodJit
