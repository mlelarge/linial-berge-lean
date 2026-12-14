import LinialBerge.Target
import LinialBergeSteps.Step0017
import Lean.Util.CollectAxioms

universe u

theorem LinialBergeFinalAudit.checked : LinialBerge.FullConjecture.{u} :=
  @LinialBerge.linialBerge

#print axioms LinialBergeFinalAudit.checked
run_cmd
  let axioms ← Lean.collectAxioms ``LinialBergeFinalAudit.checked
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun a => !allowed.contains a
  unless forbidden.isEmpty do
    throwError m!"Unexpected axioms: {forbidden}"
  Lean.logInfo "LinialBerge final type and axioms verified"
