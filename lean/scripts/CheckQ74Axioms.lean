import Lean
import QueenDom.CensusTight
import QueenDom.ColourAndDiagRep
import QueenDom.OddOrthodoxComplete

-- Select by source module so private theorems are included too.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    unless info.isTheorem || info.isAxiom do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless (`QueenDom).isPrefixOf env.allImportedModuleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{name} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No QueenDom declarations were audited"
  logInfo m!"Checked the axiom allowlist for {checked} QueenDom declarations."
