module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`Toth).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Start the same Lake traversal at *every* local kernel declaration, including
private lemmas, generated auxiliaries, constructors and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut generated := #[]
  let mut recursion := #[]
  let mut roots := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial then
      -- Compiling a recursive definition creates a separate implementation.
      -- Its source constant must have a total kernel definition.
      let .str parent "_unsafe_rec" := n | throw (IO.userError s!"Unexpected recursion {n}")
      let some (.defnInfo defn) := env.constMap[parent]?
        | throw (IO.userError s!"Missing kernel definition {parent}")
      unless defn.safety == .safe do throw (IO.userError s!"Non-total parent {parent}")
      recursion := recursion.push n
    if !ci.isPartial && !ci.isUnsafe then roots := roots.push n
    if ci.isUnsafe then
      -- The compiler emits these implementations for the two enumeration types.
      -- Keep both in the dependency traversal below.
      unless n == `Toth.Readers.Circuit.Group3.ctorIdx._impl ||
          n == `Toth.Trace.Room.Account.Tube.Passage.Phase.ctorIdx._impl do
        throw (IO.userError s!"Unexpected implementation {n}")
      generated := generated.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  IO.println s!"{label} implementation details for {recursion.size} recursive definitions and {generated.size} enumeration types."
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  -- The logical closure excludes executable implementations. Traverse them too
  -- to check dependencies without allowing them to justify any theorem.
  IO.ofExcept <| (Lake.Check.Axioms.loop.run ctx).run'
    { checked with worklist := recursion ++ generated }
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  let goal := `Toth.no_infinite_cycles
  let some (.thmInfo question) := challenge.constMap[goal]?
    | throw (IO.userError "Missing independent statement")
  unless names == #[goal] && question.value.consumeMData.isSorry &&
      !question.value.consumeMData.isSyntheticSorry do
    throw (IO.userError "Expected exactly the intentional top-level statement placeholder")
  auditAll "Challenge model" challenge (challengeLocals.filter (· != goal)) permitted
  IO.println "One independent statement placeholder, outside the solution."
  let some (.thmInfo target) := solution.constMap[goal]?
    | throw (IO.userError "No final proof")
  unless target.levelParams.isEmpty && target.type == .const `Toth.TothConjecture [] do
    throw (IO.userError "Final theorem must have the exact goal and no parameters")
  IO.println "The solution proves Toth.TothConjecture without additional hypotheses."
  let model := #[`Toth.TothConjecture]
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println "The two copies of the complete model and goal match."
  IO.println "Local interface diagnostic only. No export or kernel replay."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} declarations and dependencies match for {names.size} targets"
