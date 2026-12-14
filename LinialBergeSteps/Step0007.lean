module

public import LinialBergeSteps.Step0006
public import LinialBerge.BranchTargets
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

/-- An acyclic certificate consists of a path partition and stable-cut pairs
whose signed cardinalities pay for its norm. The stable sets are pairwise
disjoint, while the cut sets need not be. Integer subtraction is essential:
negative individual contributions must not be truncated. -/
structure AcyclicCertificate (H : Digraph V) (k : ℕ) where
  partition : PathPartition H
  pairs : Fin k → StableCutPair H
  disjoint_S : ∀ i j, i ≠ j → Disjoint (pairs i).S (pairs j).S
  norm_le_sum : (partition.norm k : ℤ) ≤
    ∑ i, (((pairs i).S.card : ℤ) - ((pairs i).T.card : ℤ))

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- Thin every stable set in an acyclic certificate using the normal forest.
The resulting stable sets form a partial coloring of the original digraph,
and summing the single-pair estimates proves the required norm bound. -/
theorem NormalForest.exists_witness_of_acyclicCertificate
    {D : Digraph V} (F : NormalForest D) {k : ℕ}
    (A : AcyclicCertificate F.kept k) :
    ∃ P : PathPartition D, ∃ C : PartialColoring D k,
      P.norm k ≤ C.size := by
  classical
  have hex : ∀ i : Fin k, ∃ M : Finset V,
      M ⊆ (A.pairs i).S ∧ Stable D M ∧
        (A.pairs i).S.card ≤ M.card + (A.pairs i).T.card := by
    intro i
    exact StableCutPair.exists_stable_subset_card_bound_of_normalForest
      F (A.pairs i)
  choose M hM using hex
  let C : PartialColoring D k :=
    { classes := M
      stable_classes := fun i => (hM i).2.1
      disjoint_classes := by
        intro i j hij
        refine Finset.disjoint_left.mpr ?_
        intro v hvi hvj
        exact (Finset.disjoint_left.mp (A.disjoint_S i j hij))
          ((hM i).1 hvi) ((hM j).1 hvj) }
  have hterm (i : Fin k) :
      ((A.pairs i).S.card : ℤ) - ((A.pairs i).T.card : ℤ) ≤
        ((M i).card : ℤ) := by
    have hi : ((A.pairs i).S.card : ℤ) ≤
        ((M i).card : ℤ) + ((A.pairs i).T.card : ℤ) := by
      exact_mod_cast (hM i).2.2
    linarith
  have hsum :
      (∑ i, (((A.pairs i).S.card : ℤ) -
        ((A.pairs i).T.card : ℤ))) ≤
        ∑ i, ((M i).card : ℤ) := by
    exact Finset.sum_le_sum fun i _ => hterm i
  have hnormZ : (A.partition.norm k : ℤ) ≤
      ∑ i, ((M i).card : ℤ) :=
    A.norm_le_sum.trans hsum
  have hnorm : A.partition.norm k ≤ ∑ i, (M i).card := by
    exact_mod_cast hnormZ
  refine ⟨A.partition.lift F.included, C, ?_⟩
  rw [lift_norm_eq]
  change A.partition.norm k ≤ ∑ i, (M i).card
  exact hnorm

end FiniteVertices

end LinialBerge
