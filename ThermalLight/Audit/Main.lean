import Lean.CoreM
import Lean.Replay
import Audit.Parse

/-!
Read the published proof as data, and check it against the very same Mathlib
declarations that occur in the thermal statements. No checker command adds a
postulate. New declarations pass through the Lean kernel, including the final
applications. The resulting environment exists only for this process.
-/

open Lean

abbrev KEnv := Lean.Kernel.Environment

def logStep (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

def upstream : Name :=
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

/-- Walk both proof values and types. Reject every nonstandard axiom. -/
def checkAxioms (env : KEnv) (root : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"Unexpected axiom {name}"
      axioms := axioms.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  logStep s!"{root} depends on axioms {axioms.toList}."

def discharge (env : KEnv) (source target : Name) : IO KEnv := do
  let some (.thmInfo th) := env.find? source |
    throw <| IO.userError s!"Missing theorem {source}"
  unless th.levelParams.isEmpty && th.type.isForall &&
      th.type.bindingDomain!.isConstOf `ThermalLight.OddZetaIndependence &&
      !th.type.bindingBody!.hasLooseBVars do
    throw <| IO.userError s!"Unexpected statement for {source}"
  if (env.find? target).isSome then throw <| IO.userError "Target is already defined"
  let proof := mkApp (mkConst source) (mkConst upstream)
  let d := Declaration.thmDecl {
    name := target, levelParams := [], type := th.type.bindingBody!, value := proof
  }
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
  | .ok next =>
    logStep s!"Kernel accepted {target} with the independence premise discharged."
    checkAxioms next target
    return next

def main (args : List String) : IO Unit := do
  let [input] := args | throw <| IO.userError "Expected one uncompressed solution export"
  initSearchPath (← findSysroot)
  logStep s!"Lean {Lean.versionString}. Importing the thermal proofs."
  let localEnv ← importModules #[{ module := `ThermalLight }] {} 0
  let base := localEnv.toKernelEnv
  if (base.find? upstream).isSome then throw <| IO.userError "Unexpected upstream dependency"
  logStep "Checking the unconditional thermal theorems."
  for lemmaName in [`ThermalLight.attainability, `ThermalLight.infinite_support,
      `ThermalLight.spectrum_close] do
    checkAxioms base lemmaName
  logStep "Reading the solution export."
  let parsed ← IO.FS.withFile input .read fun h => LeanExport.parseStream (.ofHandle h)
  let some (.thmInfo _) := parsed.constMap[upstream]? |
    throw <| IO.userError "Missing proof in the input export"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in parsed.constMap do
    if (base.find? n).isSome then continue
    if let .axiomInfo _ := ci then throw <| IO.userError s!"Extra axiom in export {n}"
    fresh := fresh.insert n ci
  logStep s!"Replaying {fresh.size} new declarations against the local imports."
  let checked ← base.replay fresh
  let some (.thmInfo _) := checked.find? upstream |
    throw <| IO.userError "Upstream proof did not reach the kernel"
  logStep "Kernel replay succeeded."
  checkAxioms checked upstream
  let env ← discharge checked `ThermalLight.finite_odd_bound `ThermalLight.verified_finite_odd_bound
  let env ← discharge env `ThermalLight.two_source_fifth `ThermalLight.verified_two_source_fifth
  let env ← discharge env `ThermalLight.independent_subset `ThermalLight.verified_independent_subset
  let env ← discharge env `ThermalLight.sharp_pair `ThermalLight.verified_sharp_pair
  let env ← discharge env `ThermalLight.saturation `ThermalLight.verified_saturation
  discard <| discharge env `ThermalLight.sharp_selection `ThermalLight.verified_sharp_selection
  logStep "All proof checks passed."
