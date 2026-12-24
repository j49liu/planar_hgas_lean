import PlanarHgas
import Lean.Util.CollectAxioms

/-! Check every constant in every project module, including private
helpers and the declarations Lean generates for inductive types. -/
open Lean

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`PlanarHgas).isPrefixOf name do continue
    modules := modules + 1
    for c in data.constants do
      if c.isAxiom then throwError "Unexpected assumption {c.name} in {name}"
      for dep in ← collectAxioms c.name do
        unless allowed.contains dep do
          throwError "Unapproved dependency {dep} in {name}, declaration {c.name}"
      if c.isTheorem then proofs := proofs + 1
      declarations := declarations + 1
  if modules ≤ 1 || proofs == 0 then throwError "No project theorems imported"
  logInfo m!"Checked {declarations} constants, including {proofs} theorem declarations, in {modules} modules including the root."
