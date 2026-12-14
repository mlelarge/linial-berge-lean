#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake env lean --stdin <<'LEAN'
import LinialBerge.Target
import LinialBergeSteps.Step0017
import Solution
import Lean.Util.CollectAxioms

universe u

theorem LinialBergeFinalAudit.checked : LinialBerge.FullConjecture.{u} :=
  @LinialBerge.linialBerge

#print axioms LinialBergeRegistry.pathPartitionDuality
run_cmd
  let axioms ← Lean.collectAxioms ``LinialBergeRegistry.pathPartitionDuality
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun a => !allowed.contains a
  unless forbidden.isEmpty do
    throwError m!"Unexpected axioms: {forbidden}"
  Lean.logInfo "LinialBerge final type and axioms verified"
LEAN
