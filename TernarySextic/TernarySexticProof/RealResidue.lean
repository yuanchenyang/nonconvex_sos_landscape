import TernarySextic.TernarySexticProof.Certificate
import TernarySextic.TernarySexticProof.Nonisotropic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- A one-dimensional field extension of `ℝ` is exhausted by its scalar
embedding. -/
theorem algebraMap_surjective_of_finrank_eq_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 1) :
    Function.Surjective (algebraMap ℝ K) := by
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ K := by
    simp [hK]
  have hinj : Function.Injective (Algebra.linearMap ℝ K) := by
    exact (algebraMap ℝ K).injective
  have hsurj : Function.Surjective (Algebra.linearMap ℝ K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  simpa only [Algebra.coe_linearMap] using hsurj

/-- Over a one-dimensional real residue field, every nonzero coefficient
vector has nonzero sum of squares. -/
theorem coefficientSumSq_ne_zero_of_finrank_eq_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 1)
    {c : Fin 5 → K} (hc : c ≠ 0) :
    coefficientSumSq c ≠ 0 := by
  have hsurj := algebraMap_surjective_of_finrank_eq_one hK
  choose r hr using fun i : Fin 5 ↦ hsurj (c i)
  have hrne : r ≠ 0 := by
    intro hrzero
    apply hc
    funext i
    rw [← hr i]
    simp [hrzero]
  have hrpos : 0 < ∑ i : Fin 5, (r i) ^ 2 :=
    sum_sq_pos_of_ne_zero r hrne
  intro hczero
  have hmap : algebraMap ℝ K (∑ i : Fin 5, (r i) ^ 2) = 0 := by
    calc
      algebraMap ℝ K (∑ i : Fin 5, (r i) ^ 2) =
          ∑ i : Fin 5, (algebraMap ℝ K (r i)) ^ 2 := by
        simp
      _ = coefficientSumSq c := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hr i]
      _ = 0 := hczero
  have hrzero : (∑ i : Fin 5, (r i) ^ 2) = 0 :=
    (algebraMap ℝ K).injective (by simpa using hmap)
  linarith

/-- Any nonzero subspace over a one-dimensional real residue field contains
a nonisotropic coefficient vector. -/
theorem exists_mem_sum_sq_ne_zero_of_finrank_eq_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 1)
    (W : Submodule K (Fin 5 → K)) (hW : W ≠ ⊥) :
    ∃ c : Fin 5 → K, c ∈ W ∧ coefficientSumSq c ≠ 0 := by
  obtain ⟨c, hcW, hc⟩ := W.ne_bot_iff.mp hW
  exact ⟨c, hcW, coefficientSumSq_ne_zero_of_finrank_eq_one hK hc⟩

/-- Sharp local criterion used by the ternary-sextic interpolation proof:
at real residues a nonzero relation suffices, while at every other residue
a three-dimensional relation space contains a nonisotropic vector. -/
theorem exists_mem_sum_sq_ne_zero_of_sharp_residue_bounds
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (W : Submodule K (Fin 5 → K))
    (hnonzero : W ≠ ⊥)
    (hlarge : Module.finrank ℝ K ≠ 1 →
      3 ≤ Module.finrank K W) :
    ∃ c : Fin 5 → K, c ∈ W ∧ coefficientSumSq c ≠ 0 := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  by_cases hK : Module.finrank ℝ K = 1
  · exact exists_mem_sum_sq_ne_zero_of_finrank_eq_one hK W hnonzero
  · exact exists_mem_sum_sq_ne_zero_of_finrank_ge_three W (hlarge hK)

end TernarySextic
