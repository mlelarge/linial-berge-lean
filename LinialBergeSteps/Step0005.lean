module

public import LinialBergeSteps.Step0004
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

/-- A stable set `S` with a cut set `T`: every directed path in `H` between
distinct vertices of `S` has an internal vertex in `T`. -/
structure StableCutPair (H : Digraph V) where
  S : Finset V
  T : Finset V
  disjoint_ST : Disjoint S T
  stable_S : Stable H S
  cut : ∀ {u v : V}, u ∈ S → v ∈ S → u ≠ v →
    ∀ p : List V, IsPath H p → p.head? = some u →
      p.getLast? = some v → ∃ t ∈ T, t ∈ p.tail.dropLast

/-- An arc of `D` absent from `H` points from a vertex to one of its strict
ancestors. -/
def OmittedArcsToAncestors (D H : Digraph V) (A : V → V → Prop) : Prop :=
  ∀ u v, D.arc u v → ¬ H.arc u v → A v u

/-- Any two strict ancestors of a vertex are comparable. -/
def AncestorsComparable (A : V → V → Prop) : Prop :=
  ∀ ⦃u v t : V⦄, A u t → A v t → A u v ∨ u = v ∨ A v u

/-- `u` is a nearest strict `S`-ancestor of `t` if there is no vertex of `S`
strictly between `u` and `t`. -/
def IsNearestAncestor (A : V → V → Prop) (S : Finset V)
    (u t : V) : Prop :=
  u ∈ S ∧ A u t ∧ ∀ w ∈ S, A u w → ¬ A w t

/-- The vertices of `S` having no strict descendant in `S`. -/
noncomputable def minimalElements (A : V → V → Prop) (S : Finset V) :
    Finset V := by
  classical
  exact S.filter fun u => ∀ v ∈ S, ¬ A u v

@[simp] lemma mem_minimalElements (A : V → V → Prop) (S : Finset V)
    {u : V} :
    u ∈ minimalElements A S ↔ u ∈ S ∧ ∀ v ∈ S, ¬ A u v := by
  classical
  simp [minimalElements]

/-- Stability in `H`, together with the omitted-arc property, makes the
vertices without strict `S`-descendants stable in the original digraph. -/
theorem stable_minimalElements {D H : Digraph V} {A : V → V → Prop}
    (homitted : OmittedArcsToAncestors D H A)
    {S : Finset V} (hS : Stable H S) :
    Stable D (minimalElements A S) := by
  classical
  intro u hu v hv huv
  rcases (mem_minimalElements A S).mp hu with ⟨huS, _⟩
  rcases (mem_minimalElements A S).mp hv with ⟨hvS, hvmin⟩
  by_cases hHuv : H.arc u v
  · exact hS u huS v hvS hHuv
  · exact hvmin u huS (homitted u v huv hHuv)

/-- Comparability of ancestors makes the nearest strict `S`-ancestor unique. -/
theorem nearestAncestor_unique {A : V → V → Prop}
    (hcomp : AncestorsComparable A) {S : Finset V} {u v t : V}
    (hu : IsNearestAncestor A S u t)
    (hv : IsNearestAncestor A S v t) :
    u = v := by
  rcases hu with ⟨huS, hut, huNearest⟩
  rcases hv with ⟨hvS, hvt, hvNearest⟩
  rcases hcomp hut hvt with huv | huv | hvu
  · exact False.elim (huNearest v hvS huv hvt)
  · exact huv
  · exact False.elim (hvNearest u huS hvu hut)

section DecidableVertices

variable [DecidableEq V]

/-- Split `S` into its minimal part and the complement. An injection of the
complement into `T` gives the basic stable-cut cardinality inequality. -/
lemma card_le_minimalElements_add_card_of_injOn
    (A : V → V → Prop) (S T : Finset V) (f : V → V)
    (hf : ∀ u ∈ S \ minimalElements A S, f u ∈ T)
    (hinj : ∀ u ∈ S \ minimalElements A S,
      ∀ v ∈ S \ minimalElements A S, f u = f v → u = v) :
    S.card ≤ (minimalElements A S).card + T.card := by
  classical
  have hcard : (S \ minimalElements A S).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      exact hf u hu
    · intro u hu v hv huv
      exact hinj u hu v hv huv
  have hMsub : minimalElements A S ⊆ S := by
    intro u hu
    exact ((mem_minimalElements A S).mp hu).1
  have hunion : minimalElements A S ∪ (S \ minimalElements A S) = S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hu
      rcases hu with hu | hu
      · exact hMsub hu
      · exact hu.1
    · intro hu
      by_cases huM : u ∈ minimalElements A S
      · exact Or.inl huM
      · exact Or.inr ⟨hu, huM⟩
  have hdisj : Disjoint (minimalElements A S) (S \ minimalElements A S) := by
    refine Finset.disjoint_left.mpr ?_
    intro u huM hu
    exact (Finset.mem_sdiff.mp hu).2 huM
  have hpartition :
      (minimalElements A S).card + (S \ minimalElements A S).card =
        S.card := by
    calc
      (minimalElements A S).card + (S \ minimalElements A S).card =
          (minimalElements A S ∪ (S \ minimalElements A S)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ = S.card := by rw [hunion]
  calc
    S.card = (minimalElements A S).card + (S \ minimalElements A S).card :=
      hpartition.symm
    _ ≤ (minimalElements A S).card + T.card :=
      Nat.add_le_add_left hcard (minimalElements A S).card

/-- Assigning each nonminimal vertex its nearest strict `S`-ancestor's cut
vertex gives the required injection, and hence the single-pair bound. -/
theorem StableCutPair.card_le_minimalElements_add_card_of_nearest
    {H : Digraph V} (C : StableCutPair H) {A : V → V → Prop}
    (hcomp : AncestorsComparable A) (f : V → V)
    (hfT : ∀ u ∈ C.S \ minimalElements A C.S, f u ∈ C.T)
    (hfnearest : ∀ u ∈ C.S \ minimalElements A C.S,
      IsNearestAncestor A C.S u (f u)) :
    C.S.card ≤ (minimalElements A C.S).card + C.T.card := by
  refine card_le_minimalElements_add_card_of_injOn
    A C.S C.T f hfT ?_
  intro u hu v hv huv
  have hvnearest := hfnearest v hv
  rw [← huv] at hvnearest
  exact nearestAncestor_unique hcomp (hfnearest u hu) hvnearest

/-- Abstract single-pair bound: there is a `D`-stable subset `M ⊆ S` with
`|S| ≤ |M| + |T|`. The remaining forest work is to construct the nearest
ancestor assignment required here. -/
theorem StableCutPair.exists_stable_subset_card_bound_of_nearest
    {D H : Digraph V} (C : StableCutPair H) {A : V → V → Prop}
    (homitted : OmittedArcsToAncestors D H A)
    (hcomp : AncestorsComparable A) (f : V → V)
    (hfT : ∀ u ∈ C.S \ minimalElements A C.S, f u ∈ C.T)
    (hfnearest : ∀ u ∈ C.S \ minimalElements A C.S,
      IsNearestAncestor A C.S u (f u)) :
    ∃ M : Finset V, M ⊆ C.S ∧ Stable D M ∧
      C.S.card ≤ M.card + C.T.card := by
  refine ⟨minimalElements A C.S, ?_, ?_, ?_⟩
  · intro u hu
    exact ((mem_minimalElements A C.S).mp hu).1
  · exact stable_minimalElements (D := D) (H := H) (A := A)
      homitted C.stable_S
  · exact C.card_le_minimalElements_add_card_of_nearest
      hcomp f hfT hfnearest

end DecidableVertices

end LinialBerge
