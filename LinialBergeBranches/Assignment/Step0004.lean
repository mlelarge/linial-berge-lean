module

public import LinialBergeBranches.Assignment.Step0003
public import LinialBerge.BranchTargets
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

namespace LinialBerge

universe u

namespace Assignment

open scoped BigOperators

/-- A minimum-total signed integer cover admits a permutation all of whose
entries are tight. Hall's theorem supplies an injective system of tight
entries, which is surjective because the vertex type is finite. -/
theorem exists_tight_permutation
    {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (hmin : ∀ a' b' : V → ℤ,
      (∀ i j, w i j ≤ a' i + b' j) →
      (∑ i, a i) + (∑ j, b j) ≤
        (∑ i, a' i) + (∑ j, b' j)) :
    ∃ σ : Equiv.Perm V, ∀ i, a i + b (σ i) = w i (σ i) := by
  have hHall : ∀ X : Finset V,
      X.card ≤ (X.biUnion (tightNeighbors w a b)).card := by
    intro X
    simpa only [tightNeighborhood] using
      (tightNeighborhood_hall w a b hcover hmin X)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (tightNeighbors w a b)).mp hHall
  have hf_surj : Function.Surjective f :=
    Finite.surjective_of_injective hf_inj
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, ?_⟩
  intro i
  have hi : w i (f i) = a i + b (f i) :=
    (mem_tightNeighbors w a b i (f i)).mp (hf_mem i)
  exact hi.symm

end Assignment

/-- Integral assignment duality for a bounded nonnegative square matrix. -/
theorem integralAssignmentDuality : AssignmentDuality.{u} := by
  intro V _ _ k w hw
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      letI : IsEmpty V := hV
      exact Assignment.duality_of_isEmpty k w
  | inr hV =>
      letI : Nonempty V := hV
      obtain ⟨a, b, hcover, hmin⟩ :=
        Assignment.exists_minimal_cover k w hw
      obtain ⟨σ, htight⟩ :=
        Assignment.exists_tight_permutation w a b hcover hmin
      obtain ⟨j₀, hj₀⟩ := Finite.exists_min b
      obtain ⟨a', b', ha', hb', hcover', htight'⟩ :=
        Assignment.normalize_tight_cover
          k w hw σ a b hcover htight j₀ hj₀
      exact ⟨σ, a', b', ha', hb', hcover', htight'⟩

end LinialBerge
