import BloodJit.Operator

/-!
# Leaving and entering the code

The parts of the image around the functions: storing the host's registers, reporting a
status, returning to the host and continuing with its answer.
-/

namespace BloodJit

section
variable {E : Env} {p : Prog} {K : Nat}

theorem return_address (base : Word) {n : Nat} (h : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem Global.cell (G : Global E p K) {i : Nat} (hi : i < blockWords) :
    E.addr K + (words (i : Int)).signExtend 64 = E.addr (K + i) ∧
      E.slot? (E.addr (K + i)) = some (K + i) := by
  have := G.block
  simp only [blockWords] at hi this
  exact ⟨addr_offset (by omega) (by omega) (by omega), slot_addr G.stack (by omega)⟩

theorem run_store (G : Global E p K) {q : Mach} {pos i : Nat} {b : Base} {r : Reg} {is : List Instr}
    (hi : i < blockWords) (hp : q.pc = pos) (hr : q.regs b.reg = E.addr K)
    (at_ : At E pos (.store b (words (i : Int)) r :: is)) :
    Reach E q ((q.write (K + i) (q.regs r)).goto (pos + 7)) :=
  .one at_ hp (by simp only [exec, hr, (G.cell hi).1, (G.cell hi).2, Option.map_some, size])

theorem run_load (G : Global E p K) {q : Mach} {pos i : Nat} {b : Base} {r : Reg} {is : List Instr}
    (hi : i < blockWords) (hp : q.pc = pos) (hr : q.regs b.reg = E.addr K)
    (at_ : At E pos (.load r b (words (i : Int)) :: is)) :
    Reach E q ((q.set r (q.mem (K + i))).goto (pos + 7)) :=
  .one at_ hp (by simp only [exec, hr, (G.cell hi).1, (G.cell hi).2, Option.map_some, size])

/-- Both entry points store the host's registers and load those of the machine. -/
theorem run_save (G : Global E p K) {m : Mach} {pos : Nat} {is : List Instr}
    (at_ : At E pos (saveCode ++ is)) (hpc : m.pc = pos) (rdi : m.regs .rdi = E.addr K)
    (entry : m.entry = m.regs) (ctxPtr : m.mem (K + 7) = E.ctxBase)
    (ctxLen : m.mem (K + 8) = BitVec.ofNat 64 E.ctx.length) (away : E.Away (m.regs .rsp))
    (replies : ∀ r, r ∈ m.replies → r.regs .rdi = E.addr K ∧ E.Away (r.regs .rsp)) :
    ∃ m', Reach E m m' ∧ m'.pc = pos + 80 ∧ Session E K m' ∧ m'.regs .rdi = E.addr K ∧
      m'.regs .r12 = E.ctxBase ∧ m'.regs .r13 = BitVec.ofNat 64 E.ctx.length ∧
      m'.regs .rbx = m.mem (K + 9) ∧ m'.regs .r14 = m.mem (K + 10) ∧ m'.regs .r15 = E.addr K ∧
      (∀ k, k < K ∨ K + 7 ≤ k → m'.mem k = m.mem k) ∧ m'.replies = m.replies := by
  have a₀ : At E pos (_ :: _) := at_
  have a₁ : At E (pos + 7) _ := a₀.tail
  have a₂ : At E (pos + 14) _ := a₁.tail
  have a₃ : At E (pos + 21) _ := a₂.tail
  have a₄ : At E (pos + 28) _ := a₃.tail
  have a₅ : At E (pos + 35) _ := a₄.tail
  have a₆ : At E (pos + 42) _ := a₅.tail
  have a₇ : At E (pos + 49) _ := a₆.tail
  have a₈ : At E (pos + 56) _ := a₇.tail
  have a₉ : At E (pos + 63) _ := a₈.tail
  have a₁₀ : At E (pos + 70) _ := a₉.tail
  have a₁₁ : At E (pos + 77) _ := a₁₀.tail
  let q₁ := (m.write (K + 0) (m.regs .rsp)).goto (pos + 7)
  let q₂ := (q₁.write (K + 1) (m.regs .rbx)).goto (pos + 14)
  let q₃ := (q₂.write (K + 2) (m.regs .rbp)).goto (pos + 21)
  let q₄ := (q₃.write (K + 3) (m.regs .r12)).goto (pos + 28)
  let q₅ := (q₄.write (K + 4) (m.regs .r13)).goto (pos + 35)
  let q₆ := (q₅.write (K + 5) (m.regs .r14)).goto (pos + 42)
  let q₇ := (q₆.write (K + 6) (m.regs .r15)).goto (pos + 49)
  have s₁ : Reach E m q₁ := run_store G (b := .rdi) (by decide) hpc rdi a₀
  have s₂ : Reach E q₁ q₂ := run_store G (b := .rdi) (q := q₁) (by decide) rfl rdi a₁
  have s₃ : Reach E q₂ q₃ := run_store G (b := .rdi) (q := q₂) (by decide) rfl rdi a₂
  have s₄ : Reach E q₃ q₄ := run_store G (b := .rdi) (q := q₃) (by decide) rfl rdi a₃
  have s₅ : Reach E q₄ q₅ := run_store G (b := .rdi) (q := q₄) (by decide) rfl rdi a₄
  have s₆ : Reach E q₅ q₆ := run_store G (b := .rdi) (q := q₅) (by decide) rfl rdi a₅
  have s₇ : Reach E q₆ q₇ := run_store G (b := .rdi) (q := q₆) (by decide) rfl rdi a₆
  have mem₇ : ∀ k, (k < K ∨ K + 7 ≤ k) → q₇.mem k = m.mem k := by
    intro k hk
    have : ∀ i, i < 7 → k ≠ K + i := fun i hi => by omega
    simp [q₇, q₆, q₅, q₄, q₃, q₂, q₁, Mach.write, Mach.goto, this 1 (by decide),
      this 2 (by decide), this 3 (by decide), this 4 (by decide), this 5 (by decide), this 6 (by decide),
      show k ≠ K by omega]
  let q₈ := (q₇.set .r12 (q₇.mem (K + 7))).goto (pos + 56)
  let q₉ := (q₈.set .r13 (q₇.mem (K + 8))).goto (pos + 63)
  let q₁₀ := (q₉.set .rbx (q₇.mem (K + 9))).goto (pos + 70)
  let q₁₁ := (q₁₀.set .r14 (q₇.mem (K + 10))).goto (pos + 77)
  have s₈ : Reach E q₇ q₈ := run_load G (b := .rdi) (q := q₇) (by decide) rfl rdi a₇
  have s₉ : Reach E q₈ q₉ := run_load G (b := .rdi) (q := q₈) (by decide) rfl rdi a₈
  have s₁₀ : Reach E q₉ q₁₀ := run_load G (b := .rdi) (q := q₉) (by decide) rfl rdi a₉
  have s₁₁ : Reach E q₁₀ q₁₁ := run_load G (b := .rdi) (q := q₁₀) (by decide) rfl rdi a₁₀
  let q₁₂ := (q₁₁.set .r15 (E.addr K)).goto (pos + 80)
  have s₁₂ : Reach E q₁₁ q₁₂ := .one a₁₁ rfl (by
    have e : q₁₁.regs .rdi = E.addr K := rdi
    simp only [exec, e, size]; rfl)
  refine ⟨q₁₂, s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans (s₈.trans (s₉.trans
    (s₁₀.trans (s₁₁.trans s₁₂)))))))))), rfl, ⟨?_, ?_, ?_, ?_, replies⟩, rdi, ?_, ?_, ?_, ?_, rfl, mem₇, rfl⟩
  · intro i r hi
    have h7 : i < 7 := (List.getElem?_eq_some_iff.mp hi).1
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    show q₇.mem (K + i) = m.entry r
    rw [entry]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [calleeSaved, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi
       subst hi
       simp [q₇, q₆, q₅, q₄, q₃, q₂, q₁, Mach.write, Mach.goto])
  · show q₇.mem (K + 7) = _
    rw [mem₇ _ (by omega), ctxPtr]
  · show q₇.mem (K + 8) = _
    rw [mem₇ _ (by omega), ctxLen]
  · show E.Away (m.entry .rsp)
    rw [entry]; exact away
  · show q₇.mem (K + 7) = _
    rw [mem₇ _ (by omega), ctxPtr]
  · show q₇.mem (K + 8) = _
    rw [mem₇ _ (by omega), ctxLen]
  · show q₇.mem (K + 9) = _
    rw [mem₇ _ (by omega)]
  · show q₇.mem (K + 10) = _
    rw [mem₇ _ (by omega)]

/-- Writes the status, restores the host's registers and stops at `ret`. -/
theorem run_finish {m : Mach} {left : Word} (G : Global E p K) (hpc : m.pc = finishPos)
    (r15 : m.regs .r15 = E.addr K) (rbx : m.regs .rbx = left) (session : Session E K m) :
    ∃ m', Reach E m m' ∧ (m'.pc = exitPos ∧ decode (E.code.drop exitPos) = some (.ret, 1)) ∧
      (∀ r, r ∈ calleeSaved → m'.regs r = m.entry r) ∧ m'.mem (K + 11) = m.regs .rax ∧
      m'.mem (K + 9) = left ∧ (∀ k, k ≠ K + 11 → k ≠ K + 9 → m'.mem k = m.mem k) ∧
      m'.entry = m.entry ∧ m'.replies = m.replies := by
  have a₀ : At E 109 (_ :: _) := G.finishAt
  have a₁ : At E 116 _ := a₀.tail
  have a₂ : At E 123 _ := a₁.tail
  have a₃ : At E 130 _ := a₂.tail
  have a₄ : At E 137 _ := a₃.tail
  have a₅ : At E 144 _ := a₄.tail
  have a₆ : At E 151 _ := a₅.tail
  have a₇ : At E 158 _ := a₆.tail
  have a₈ : At E 165 _ := a₇.tail
  have a₉ : At E 172 _ := a₈.tail
  let q₁ := (m.write (K + 11) (m.regs .rax)).goto 116
  have s₁ : Reach E m q₁ := run_store G (b := .r15) (i := 11) (by decide) hpc r15 a₀
  let q₂ := (q₁.write (K + 9) (m.regs .rbx)).goto 123
  have s₂ : Reach E q₁ q₂ := run_store G (b := .r15) (q := q₁) (i := 9) (by decide) rfl r15 a₁
  have mem₂ : ∀ k, k ≠ K + 11 → k ≠ K + 9 → q₂.mem k = m.mem k := by
    intro k h1 h2; simp [q₂, q₁, Mach.write, Mach.goto, h1, h2]
  let q₃ := (q₂.set .rbx (q₂.mem (K + 1))).goto 130
  let q₄ := (q₃.set .rbp (q₂.mem (K + 2))).goto 137
  let q₅ := (q₄.set .r12 (q₂.mem (K + 3))).goto 144
  let q₆ := (q₅.set .r13 (q₂.mem (K + 4))).goto 151
  let q₇ := (q₆.set .r14 (q₂.mem (K + 5))).goto 158
  let q₈ := (q₇.set .rsp (q₂.mem (K + 0))).goto 165
  let q₉ := (q₈.set .r15 (q₂.mem (K + 6))).goto 172
  have s₃ : Reach E q₂ q₃ := run_load G (b := .r15) (q := q₂) (i := 1) (by decide) rfl r15 a₂
  have s₄ : Reach E q₃ q₄ := run_load G (b := .r15) (q := q₃) (i := 2) (by decide) rfl r15 a₃
  have s₅ : Reach E q₄ q₅ := run_load G (b := .r15) (q := q₄) (i := 3) (by decide) rfl r15 a₄
  have s₆ : Reach E q₅ q₆ := run_load G (b := .r15) (q := q₅) (i := 4) (by decide) rfl r15 a₅
  have s₇ : Reach E q₆ q₇ := run_load G (b := .r15) (q := q₆) (i := 5) (by decide) rfl r15 a₆
  have s₈ : Reach E q₇ q₈ := run_load G (b := .r15) (q := q₇) (i := 0) (by decide) rfl r15 a₇
  have s₉ : Reach E q₈ q₉ := run_load G (b := .r15) (q := q₈) (i := 6) (by decide) rfl r15 a₈
  refine ⟨q₉, s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans (s₈.trans s₉))))))),
    ⟨rfl, ?_⟩, ?_, ?_, ?_, mem₂, rfl, rfl⟩
  · obtain ⟨rest, hrest⟩ := a₉
    show decode (E.code.drop 172) = _
    rw [hrest]; exact decode_encode .ret _
  · intro r hr
    have val : ∀ i r, calleeSaved[i]? = some r → q₂.mem (K + i) = m.entry r := fun i r hi => by
      have : i < 7 := (List.getElem?_eq_some_iff.mp hi).1
      rw [mem₂ _ (by omega) (by omega), session.saved i r hi]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact val 0 _ rfl
    · exact val 1 _ rfl
    · exact val 2 _ rfl
    · exact val 3 _ rfl
    · exact val 4 _ rfl
    · exact val 5 _ rfl
    · exact val 6 _ rfl
  · show q₂.mem (K + 11) = _
    simp [q₂, q₁, Mach.write, Mach.goto]
  · show q₂.mem (K + 9) = _
    rw [← rbx]
    simp [q₂, Mach.write, Mach.goto]

/-- From the request of a waiting program to the instruction after its host call. -/
theorem run_answer {m : Mach} {r : Reply} {rest : List Reply} {left depth frame : Word} {q back : Nat}
    (G : Global E p K) (hpc : m.pc = finishPos) (r15 : m.regs .r15 = E.addr K)
    (rbx : m.regs .rbx = left) (rax : m.regs .rax = BitVec.ofNat 64 askCode) (session : Session E K m)
    (hr : m.replies = r :: rest) (d : m.mem (K + 10) = depth) (sp : m.mem (K + 13) = E.addr q)
    (fp : m.mem (K + 14) = frame) (hq : q < K) (ret : m.mem q = E.codeBase + BitVec.ofNat 64 back)
    (hb : back < 2 ^ 64) :
    ∃ m', Reach E m m' ∧ m'.pc = back ∧ m'.regs .rax = r.value ∧ m'.regs .rsp = E.addr (q + 1) ∧
      m'.regs .rbp = frame ∧ m'.regs .rbx = left ∧ m'.regs .r14 = depth ∧ m'.regs .r12 = E.ctxBase ∧
      m'.regs .r13 = BitVec.ofNat 64 E.ctx.length ∧ m'.regs .r15 = E.addr K ∧ Session E K m' ∧
      (∀ k, k < K ∨ K + blockWords ≤ k → m'.mem k = m.mem k) ∧ m'.replies = rest := by
  have hB := G.block
  simp only [blockWords] at hB
  obtain ⟨m₁, r₁, ⟨pc₁, dec₁⟩, regs₁, status₁, left₁, mem₁, entry₁, replies₁⟩ :=
    run_finish G hpc r15 rbx session
  obtain ⟨rdi, away⟩ := session.replies r (by rw [hr]; exact List.mem_cons_self)
  have cell : E.slot? (E.addr K) = some K := slot_addr G.stack (by omega)
  let m₂ : Mach := { pc := resumePos, regs := r.regs, cf := none, zf := none
                     mem := (m₁.write (K + 12) r.value).mem, entry := r.regs, replies := rest }
  have stuck : step E m₁ = none := by
    have : E.slot? (m₁.regs .rsp) = none := by
      rw [regs₁ .rsp (by decide), session.away.no_slot]
    simp only [step, pc₁, dec₁, Option.bind_some, exec, this, Option.map_none]
  have r₂ : Reach E m₁ m₂ := .head (by
    simp only [next, stuck, resume, replies₁, hr, pc₁, ite_true, rdi, cell, Option.bind_some, status₁, rax]
    rfl) (.refl _)
  have mem₂ : ∀ k, k ≠ K + 9 → k ≠ K + 11 → k ≠ K + 12 → m₂.mem k = m.mem k := by
    intro k h1 h2 h3
    show (m₁.write (K + 12) r.value).mem k = _
    simp only [Mach.write, h3, ite_false]
    exact mem₁ k h2 h1
  have a₀ : At E 419 (saveCode ++ _) := G.resumeAt
  obtain ⟨m₃, r₃, pc₃, session₃, rdi₃, r12₃, r13₃, rbx₃, r14₃, r15₃, mem₃, replies₃⟩ :=
    run_save G (m := m₂) a₀ rfl rdi rfl
      (by rw [mem₂ _ (by omega) (by omega) (by omega)]; exact session.ctxPtr)
      (by rw [mem₂ _ (by omega) (by omega) (by omega)]; exact session.ctxLen) away
      (fun s hs => session.replies s (by rw [hr]; exact List.mem_cons_of_mem _ hs))
  have a₁ : At E 499 [_, _, _, _] := a₀.right
  have a₂ : At E 506 _ := a₁.tail
  have a₃ : At E 513 _ := a₂.tail
  have a₄ : At E 520 _ := a₃.tail
  have cell₃ : ∀ k, K + 7 ≤ k → k ≠ K + 9 → k ≠ K + 11 → k ≠ K + 12 → m₃.mem k = m.mem k :=
    fun k h1 h2 h3 h4 => by rw [mem₃ k (.inr h1), mem₂ k h2 h3 h4]
  let q₁ := (m₃.set .rbp (m₃.mem (K + 14))).goto 506
  let q₂ := (q₁.set .rsp (m₃.mem (K + 13))).goto 513
  let q₃ := (q₂.set .rax (m₃.mem (K + 12))).goto 520
  have s₁ : Reach E m₃ q₁ := run_load G (b := .rdi) (i := 14) (by decide) pc₃ rdi₃ a₁
  have s₂ : Reach E q₁ q₂ := run_load G (b := .rdi) (q := q₁) (i := 13) (by decide) rfl rdi₃ a₂
  have s₃ : Reach E q₂ q₃ := run_load G (b := .rdi) (q := q₂) (i := 12) (by decide) rfl rdi₃ a₃
  have sp₃ : q₃.regs .rsp = E.addr q := by
    show m₃.mem (K + 13) = _
    rw [cell₃ _ (by omega) (by omega) (by omega) (by omega), sp]
  have low : ∀ k, k < K → m₃.mem k = m.mem k :=
    fun k hk => by rw [mem₃ k (.inl hk), mem₂ k (by omega) (by omega) (by omega)]
  let q₄ := (q₃.set .rsp (E.addr (q + 1))).goto back
  have s₄ : Reach E q₃ q₄ := .one a₄ rfl (by
    have e : q₃.mem q = E.codeBase + BitVec.ofNat 64 back := by
      show m₃.mem q = _
      rw [low q hq, ret]
    simp only [exec, sp₃, slot_addr G.stack (show q < E.slots by omega), Option.map_some, addr_succ, e,
      return_address E.codeBase hb]
    rfl)
  refine ⟨q₄, r₁.trans (r₂.trans (r₃.trans (s₁.trans (s₂.trans (s₃.trans s₄))))), rfl, ?_, rfl, ?_, ?_, ?_,
    r12₃, r13₃, r15₃, session₃.same (fun _ _ _ => rfl) rfl rfl, ?_, replies₃⟩
  · show m₃.mem (K + 12) = _
    rw [mem₃ _ (.inr (by omega))]
    show (m₁.write (K + 12) r.value).mem (K + 12) = _
    simp [Mach.write]
  · show m₃.mem (K + 14) = _
    rw [cell₃ _ (by omega) (by omega) (by omega) (by omega), fp]
  · show m₃.regs .rbx = _
    rw [rbx₃]
    show (m₁.write (K + 12) r.value).mem (K + 9) = _
    simp only [Mach.write]
    rw [ite_eq_right (by omega), left₁]
  · show m₃.regs .r14 = _
    rw [r14₃, mem₂ _ (by omega) (by omega) (by omega), d]
  · intro k hk
    simp only [blockWords] at hk
    show m₃.mem k = _
    rcases hk with hk | hk
    · exact low k hk
    · exact cell₃ k (by omega) (by omega) (by omega) (by omega)

end

end BloodJit
