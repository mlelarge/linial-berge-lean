module

public import LinialBergeSteps.Step0013
public import LinialBerge.BranchTargets
public import LinialBergeBranches.DFS.Step0011
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

/-- A path partition is jump-charged for a permutation when every path has a
vertex whose successor jump is not an arc; on a nonsingleton path this vertex
can moreover be chosen not to be a fixed point. -/
def JumpChargedPartition (H : Digraph V) (σ : Equiv.Perm V)
    (P : PathPartition H) : Prop :=
  ∀ p ∈ P.paths, ∃ z ∈ p,
    ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)

/-- Every permutation has a path partition whose paths can be paid for by
non-arc successor jumps. -/
def JumpChargedPartitionExists (H : Digraph V) : Prop :=
  ∀ σ : Equiv.Perm V, ∃ P : PathPartition H, JumpChargedPartition H σ P

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- Once jump-charged partitions are available on the retained forest, the
checked assignment, certificate, and forest-thinning arguments provide the
desired partition and coloring witnesses. -/
theorem NormalForest.exists_witness_of_jumpChargedPartition
    {D : Digraph V} (F : NormalForest D) {k : ℕ} (hk : 0 < k)
    (hcharges : JumpChargedPartitionExists F.kept) :
    ∃ P : PathPartition D, ∃ C : PartialColoring D k, P.norm k ≤ C.size := by
  classical
  obtain ⟨σ, a, b, ha, hb, hcover, htight⟩ :=
    exists_tight_split_assignment F.kept hk
  obtain ⟨P, hP⟩ := hcharges σ
  obtain ⟨A, _⟩ := exists_acyclicCertificate_of_jumpCharges
    F.kept σ hk P a b ha hb hcover htight hP
  exact F.exists_witness_of_acyclicCertificate A

end FiniteVertices

/-- The entire conjecture is reduced to constructing jump-charged partitions
on normal-forest subgraphs. Both independent existence branches are discharged
here by their checked theorems. -/
theorem linialBerge_of_jumpChargedPartitions
    (hcharges : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {D : Digraph W} (F : NormalForest D),
      JumpChargedPartitionExists F.kept) :
    FullConjecture.{u} := by
  intro W _ _ D k hk
  rcases dfsNormalForest D with ⟨F⟩
  exact F.exists_witness_of_jumpChargedPartition hk (hcharges F)

end LinialBerge
