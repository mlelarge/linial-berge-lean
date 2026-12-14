module

public import LinialBerge

@[expose] public section

namespace LinialBerge

universe u

/-- The numerical Linial–Berge conjecture in witness form. Taking the least
partition norm and greatest coloring size yields the usual inequality.
Conversely, an optimal partition and an optimal coloring supply these witnesses.
Total coverage and directed paths are part of `PathPartition`. Stability and
disjointness of the `k` color classes are part of `PartialColoring`. -/
def FullConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ),
    0 < k → ∃ P : PathPartition D, ∃ C : PartialColoring D k, P.norm k ≤ C.size

end LinialBerge
