import TernarySextic.TernarySexticProof.ExactKernelGluing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- The standard coordinate bilinear form on five-dimensional coefficient
space over a field. -/
def fiveCoordinateDot (K : Type*) [Field K] :
    LinearMap.BilinForm K (Fin 5 → K) :=
  dotProductBilin K K

@[simp] theorem fiveCoordinateDot_apply
    {K : Type*} [Field K] (x y : Fin 5 → K) :
    fiveCoordinateDot K x y = ∑ i, x i * y i := rfl

theorem fiveCoordinateDot_isSymm
    {K : Type*} [Field K] :
    (fiveCoordinateDot K).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [fiveCoordinateDot_apply]
  exact dotProduct_comm x y

theorem fiveCoordinateDot_nondegenerate
    {K : Type*} [Field K] :
    (fiveCoordinateDot K).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have hi := hx (Pi.single i 1)
    simpa [fiveCoordinateDot, dotProduct_single_one] using hi
  · intro x hx
    funext i
    have hi := hx (Pi.single i 1)
    simpa [fiveCoordinateDot, single_one_dotProduct] using hi

/-- A subspace of `K⁵` of dimension at least three contains a vector on
which the coordinate sum of squares is nonzero whenever two is nonzero.
This is the elementary Witt-index bound needed at nonreal residue fields. -/
theorem exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    {K : Type*} [Field K]
    (htwo_ne : (2 : K) ≠ 0)
    (W : Submodule K (Fin 5 → K))
    (hW : 3 ≤ Module.finrank K W) :
    ∃ c : Fin 5 → K, c ∈ W ∧ coefficientSumSq c ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hdotZero : ∀ x ∈ W, ∀ y ∈ W,
      fiveCoordinateDot K x y = 0 := by
    intro x hx y hy
    have hx0 := hnone x hx
    have hy0 := hnone y hy
    have hxy0 := hnone (x + y) (W.add_mem hx hy)
    simp only [coefficientSumSq, Pi.add_apply] at hx0 hy0 hxy0
    have htwo : (2 : K) * fiveCoordinateDot K x y = 0 := by
      simp only [fiveCoordinateDot_apply]
      calc
        (2 : K) * (∑ i, x i * y i) =
            ∑ i, (2 : K) * (x i * y i) := by
          rw [Finset.mul_sum]
        _ = ∑ i, ((x i + y i) ^ 2 - (x i) ^ 2 - (y i) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _hi
          ring
        _ =
            (∑ i, (x i + y i) ^ 2) -
              (∑ i, (x i) ^ 2) - (∑ i, (y i) ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = 0 := by rw [hxy0, hx0, hy0]; ring
    exact (mul_eq_zero.mp htwo).resolve_left htwo_ne
  have hle : W ≤ (fiveCoordinateDot K).orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hdotZero y hy x hx
  have hfinrankAmbient : Module.finrank K (Fin 5 → K) = 5 := by
    simp
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal
      fiveCoordinateDot_nondegenerate, hfinrankAmbient] at hdim
  omega

/-- Characteristic-zero specialization of the dimension-three
nonisotropy bound. -/
theorem exists_mem_sum_sq_ne_zero_of_finrank_ge_three
    {K : Type*} [Field K] [CharZero K]
    (W : Submodule K (Fin 5 → K))
    (hW : 3 ≤ Module.finrank K W) :
    ∃ c : Fin 5 → K, c ∈ W ∧ coefficientSumSq c ≠ 0 := by
  exact exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    (by norm_num) W hW

end TernarySextic
