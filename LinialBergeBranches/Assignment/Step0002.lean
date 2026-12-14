module

public import LinialBergeBranches.Assignment.Step0001
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.Assignment

universe u

open scoped BigOperators

/-- Among all signed integer covers of a bounded square matrix, there is one
whose total label weight is minimal. The excess over the diagonal lower bound
is a natural number, so its least attainable value can be selected. -/
theorem exists_minimal_cover
    {V : Type u} [Fintype V] (k : ℕ) (w : V → V → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ)) :
    ∃ a b : V → ℤ,
      (∀ i j, w i j ≤ a i + b j) ∧
      ∀ a' b' : V → ℤ,
        (∀ i j, w i j ≤ a' i + b' j) →
        (∑ i, a i) + (∑ j, b j) ≤
          (∑ i, a' i) + (∑ j, b' j) := by
  classical
  let L : ℤ := ∑ i, w i i
  let P : ℕ → Prop := fun n =>
    ∃ a b : V → ℤ,
      (∀ i j, w i j ≤ a i + b j) ∧
      (∑ i, a i) + (∑ j, b j) = L + (n : ℤ)
  have hlower (a b : V → ℤ)
      (hab : ∀ i j, w i j ≤ a i + b j) :
      L ≤ (∑ i, a i) + (∑ j, b j) := by
    have hdiag : (∑ i, w i i) ≤ ∑ i, (a i + b i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hab i i
    calc
      L = ∑ i, w i i := rfl
      _ ≤ ∑ i, (a i + b i) := hdiag
      _ = (∑ i, a i) + (∑ j, b j) := by
        rw [Finset.sum_add_distrib]
  have encode (a b : V → ℤ)
      (hab : ∀ i j, w i j ≤ a i + b j) :
      P (((∑ i, a i) + (∑ j, b j) - L).toNat) := by
    have hbase : L ≤ (∑ i, a i) + (∑ j, b j) := hlower a b hab
    have hcast :
        (↑(((∑ i, a i) + (∑ j, b j) - L).toNat) : ℤ) =
          (∑ i, a i) + (∑ j, b j) - L :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hbase)
    refine ⟨a, b, hab, ?_⟩
    change (∑ i, a i) + (∑ j, b j) =
      L + (↑(((∑ i, a i) + (∑ j, b j) - L).toNat) : ℤ)
    linarith
  have hP : ∃ n, P n := by
    let a₀ : V → ℤ := fun _ => (k : ℤ)
    let b₀ : V → ℤ := fun _ => 0
    have hab₀ : ∀ i j, w i j ≤ a₀ i + b₀ j := by
      intro i j
      dsimp [a₀, b₀]
      simpa using (hw i j).2
    refine ⟨(((∑ i, a₀ i) + (∑ j, b₀ j) - L).toNat), ?_⟩
    exact encode a₀ b₀ hab₀
  obtain ⟨a, b, hab, htotal⟩ := Nat.find_spec hP
  refine ⟨a, b, hab, ?_⟩
  intro a' b' hab'
  have hP' := encode a' b' hab'
  have hle : Nat.find hP ≤
      (((∑ i, a' i) + (∑ j, b' j) - L).toNat) :=
    Nat.find_le hP'
  have hleZ : (Nat.find hP : ℤ) ≤
      (↑(((∑ i, a' i) + (∑ j, b' j) - L).toNat) : ℤ) := by
    exact_mod_cast hle
  have hcast' :
      (↑(((∑ i, a' i) + (∑ j, b' j) - L).toNat) : ℤ) =
        (∑ i, a' i) + (∑ j, b' j) - L :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hlower a' b' hab'))
  linarith

end LinialBerge.Assignment
