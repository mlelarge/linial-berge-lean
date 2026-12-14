module

public import LinialBerge
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- A digraph with no arcs has a normal forest whose retained digraph is the
original digraph and whose ancestor relation is empty. -/
def arcFreeNormalForest (D : Digraph V)
    (hD : ∀ a b, ¬ D.arc a b) : NormalForest D where
  kept := D
  included := fun _ _ h => h
  rank := fun _ => 0
  arc_decreases := by
    intro a b hab
    exact (hD a b hab).elim
  above := fun _ _ => False
  above_decreases := by
    intro a b hab
    exact False.elim hab
  above_trans := by
    intro a b c hab _
    exact False.elim hab
  ancestors_comparable := by
    intro a b c hac _
    exact False.elim hac
  omitted := by
    intro a b hab _
    exact (hD a b hab).elim
  segment := by
    intro a b hab
    exact False.elim hab

/-- Every arc-free digraph, including every edgeless or empty digraph, admits a
normal forest. No finiteness hypothesis is needed for this base case. -/
theorem normalForest_of_arcFree (D : Digraph V)
    (hD : ∀ a b, ¬ D.arc a b) : Nonempty (NormalForest D) :=
  ⟨arcFreeNormalForest D hD⟩

/-- The empty-vertex base case for the DFS forest construction. -/
theorem normalForest_of_isEmpty [IsEmpty V] (D : Digraph V) :
    Nonempty (NormalForest D) := by
  apply normalForest_of_arcFree D
  intro a
  exact isEmptyElim a

/-- Looplessness makes every digraph on a subsingleton vertex type arc-free. -/
theorem normalForest_of_subsingleton [Subsingleton V] (D : Digraph V) :
    Nonempty (NormalForest D) := by
  apply normalForest_of_arcFree D
  intro a b hab
  have h : a = b := Subsingleton.elim a b
  subst b
  exact D.loopless a hab

end LinialBerge.DFS
