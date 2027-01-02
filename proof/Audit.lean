import Certify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom audit

The build fails if anything in this project starts to depend on more than Lean's three
standard axioms, for example on an unfinished proof or on trusted native code.
-/

open Lean Elab Command

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def audited : List Name :=
  [``BloodJit.jit_correct, ``BloodJit.jit_resumes, ``BloodJit.host_call_exists, ``BloodJit.requests_bounded,
    ``BloodJit.jit_reports_exactly, ``BloodJit.accepted_correct,
    ``BloodJit.assembleFast_eq, ``BloodJit.wfFast_eq, ``BloodJit.runFast_sound,
    ``BloodJit.CrossCheck.alu_agrees, ``BloodJit.CrossCheck.test_agrees, ``BloodJit.CrossCheck.addImm_agrees,
    ``BloodJit.CrossCheck.subImm_agrees, ``BloodJit.CrossCheck.mul_agrees, ``BloodJit.CrossCheck.div_agrees,
    ``BloodJit.CrossCheck.div_flags, ``BloodJit.CrossCheck.shl_agrees, ``BloodJit.CrossCheck.shr_agrees,
    ``BloodJit.CrossCheck.cond_agrees,
    ``BloodJit.encodeAll_loop, ``BloodJit.zeros_loop, ``BloodJit.fnsCode_loop,
    ``BloodJit.stubsCode_loop,
    ``Certificate.parse, ``Certificate.check, ``Certificate.check_sound, ``Certificate.code_unique, ``main]

/-- Every declaration of the modules `BloodJit.*` and `Certify`. -/
def projectDeclarations (env : Environment) : Array Name := Id.run do
  let mut names := #[]
  for (module, index) in env.header.moduleNames.zipIdx do
    if module.getRoot == `BloodJit || module == `Certify then
      names := names ++ env.header.moduleData[index]!.constNames
  return names

run_cmd do
  let names := projectDeclarations (← getEnv)
  for name in audited do
    unless names.contains name do throwError "the audit misses {name}"
  for name in names do
    for axiom_ in ← collectAxioms name do
      unless standardAxioms.contains axiom_ do throwError "{name} depends on {axiom_}"
  logInfo m!"audited {names.size} declarations"
