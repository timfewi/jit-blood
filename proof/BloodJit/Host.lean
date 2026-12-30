import BloodJit.Compile
import BloodJit.Decode

/-!
# The host between two runs of the code

A host call leaves the generated code through its one final `ret`, like the end of a
program. The host reads the request from the control block, writes the answer there and
enters the code again at `resumePos`. `resume` is this step. It happens only where the
processor model itself has no next step, so a run stays deterministic.
-/

namespace BloodJit

/-- The host answers a waiting program. Its new registers and flags are arbitrary, except
that `rdi` points to the control block again. It changes no slot but the one for the answer. -/
def resume (E : Env) (m : Mach) : Option Mach :=
  match m.replies with
  | [] => none
  | r :: rest =>
    if m.pc = exitPos then
      (E.slot? (r.regs .rdi)).bind fun k =>
        if m.mem (k + 11) = BitVec.ofNat 64 askCode then
          some { pc := resumePos, regs := r.regs, cf := none, zf := none
                 mem := (m.write (k + 12) r.value).mem, entry := r.regs, replies := rest }
        else none
    else none

/-- One step of the processor or, where it leaves the generated code, of the host. -/
def next (E : Env) (m : Mach) : Option Mach :=
  match step E m with
  | some m' => some m'
  | none => resume E m

theorem next_step {E : Env} {m m' : Mach} (h : step E m = some m') : next E m = some m' := by
  simp only [next, h]

inductive Reach (E : Env) : Mach → Mach → Prop
  | refl (m : Mach) : Reach E m m
  | head {a b c : Mach} : next E a = some b → Reach E b c → Reach E a c

theorem Reach.trans {E : Env} {a b c : Mach} (h : Reach E a b) (h' : Reach E b c) : Reach E a c := by
  induction h with
  | refl => exact h'
  | head s _ ih => exact .head s (ih h')

/-! ## Requests of a waiting program are stable -/

/-- The same machine with more replies to come. -/
def Mach.await (m : Mach) (more : List Reply) : Mach := { m with replies := m.replies ++ more }

theorem holds_await (c : Cond) (m : Mach) (more : List Reply) :
    c.holds (m.await more) = c.holds m := by cases c <;> rfl

section
variable (m : Mach) (more : List Reply)

theorem set_await (d : Reg) (v : Word) : (m.await more).set d v = (m.set d v).await more := rfl
theorem write_await (k : Nat) (v : Word) : (m.await more).write k v = (m.write k v).await more := rfl
theorem flags_await (cf zf : Option Bool) : (m.await more).flags cf zf = (m.flags cf zf).await more := rfl
theorem goto_await (pc : Nat) : (m.await more).goto pc = (m.goto pc).await more := rfl

theorem fault_await (c : Prop) [Decidable c] :
    Option.map (·.await more) (if c then none else some m) = if c then none else some (m.await more) := by
  split <;> rfl

end

theorem exec_await (E : Env) (i : Instr) (n : Nat) (m : Mach) (more : List Reply) :
    exec E i n (m.await more) = (exec E i n m).map (·.await more) := by
  have regs : (m.await more).regs = m.regs := rfl
  have mem : (m.await more).mem = m.mem := rfl
  cases i with
  | alu op d s =>
    cases op <;>
      simp only [exec, execAlu, regs, set_await, flags_await, goto_await, Option.map_some]
  | div s =>
    simp only [exec, regs, fault_await, set_await, flags_await, goto_await]
  | jcc c rel =>
    simp only [exec, holds_await]
    cases c.holds m with
    | none => simp only [Option.bind_none, Option.map_none]
    | some v =>
      cases v
      · simp only [Option.bind_some, Bool.false_eq_true, ite_false, goto_await, Option.map_some]
      · simp only [Option.bind_some, ite_true]
        cases branch n rel <;> rfl
  | jmp rel =>
    simp only [exec]
    cases branch n rel <;> rfl
  | call rel =>
    simp only [exec, regs]
    cases E.slot? (m.regs .rsp - 8#64) with
    | none => simp only [Option.bind_none, Option.map_none]
    | some k =>
      simp only [Option.bind_some, set_await, write_await, goto_await, Option.map_map,
        Function.comp_def]
  | _ =>
    simp only [exec, regs, mem, holds_await, set_await, write_await, flags_await, goto_await,
      Option.map_some, Option.map_map, Function.comp_def]

theorem step_await (E : Env) (m : Mach) (more : List Reply) :
    step E (m.await more) = (step E m).map (·.await more) := by
  have pc : (m.await more).pc = m.pc := rfl
  simp only [step, pc]
  cases decode (E.code.drop m.pc) with
  | none => rfl
  | some q => exact exec_await E q.1 (m.pc + q.2) m more

theorem next_await {E : Env} {a b : Mach} (h : next E a = some b) (more : List Reply) :
    next E (a.await more) = some (b.await more) := by
  simp only [next, step_await] at h ⊢
  cases hs : step E a with
  | some c => simp only [hs, Option.some.injEq] at h; subst h; rfl
  | none =>
    simp only [hs, resume] at h
    simp only [Option.map_none, resume, Mach.await]
    split at h
    · cases h
    · rename_i r rest hr
      simp only [hr, List.cons_append]
      split at h
      · rename_i hp
        simp only [hp, ite_true]
        cases hk : E.slot? (r.regs .rdi) with
        | none => simp [hk] at h
        | some k =>
          simp only [hk, Option.bind_some] at h ⊢
          split at h
          · rename_i hq
            simp only [Option.some.injEq] at h
            subst h
            simp [hq, Mach.write]
          · cases h
      · cases h

/-- With more replies the machine passes through the same states. So a program that waits for
its answer number `n` continues from exactly this state once the host has replied. -/
theorem Reach.await {E : Env} {a b : Mach} (h : Reach E a b) (more : List Reply) :
    Reach E (a.await more) (b.await more) := by
  induction h with
  | refl => exact .refl _
  | head s _ ih => exact .head (next_await s more) ih

end BloodJit
