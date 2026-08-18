import TernarySextic.TernarySexticProof.Nonisotropic
import TernarySextic.TernarySexticProof.QuadraticPairCofactors

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Local two-row relations in the `(4,4)` branch. -/

/-- A `2 × 5` coefficient matrix acting on column vectors. -/
def twoRowRelationMap
    {K : Type*} [Field K] (A : Fin 5 → Fin 2 → K) :
    (Fin 5 → K) →ₗ[K] (Fin 2 → K) where
  toFun c j := ∑ i : Fin 5, c i * A i j
  map_add' := by
    intro c d
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp only [RingHom.id_apply]
    ring

@[simp] theorem twoRowRelationMap_apply
    {K : Type*} [Field K] (A : Fin 5 → Fin 2 → K)
    (c : Fin 5 → K) (j : Fin 2) :
    twoRowRelationMap A c j = ∑ i : Fin 5, c i * A i j := rfl

/-- Five columns and only two rows leave at least three independent
relations over every residue field. -/
theorem finrank_ker_twoRowRelationMap_ge_three
    {K : Type*} [Field K] (A : Fin 5 → Fin 2 → K) :
    3 ≤ Module.finrank K (LinearMap.ker (twoRowRelationMap A)) := by
  have hrange : Module.finrank K (LinearMap.range (twoRowRelationMap A)) ≤ 2 := by
    calc
      Module.finrank K (LinearMap.range (twoRowRelationMap A)) ≤
          Module.finrank K (Fin 2 → K) :=
        (LinearMap.range (twoRowRelationMap A)).finrank_le
      _ = 2 := by simp
  have hrankNullity := (twoRowRelationMap A).finrank_range_add_finrank_ker
  have hdomain : Module.finrank K (Fin 5 → K) = 5 := by simp
  rw [hdomain] at hrankNullity
  omega

/-- Every residue-field `2 × 5` matrix has a nonisotropic exact relation.
This is the local relation input needed by exact-kernel gluing in the flat
`(4,4)` branch. -/
theorem exists_nonisotropic_twoRowRelation
    {K : Type*} [Field K] [CharZero K]
    (A : Fin 5 → Fin 2 → K) :
    ∃ c : Fin 5 → K,
      twoRowRelationMap A c = 0 ∧ coefficientSumSq c ≠ 0 := by
  obtain ⟨c, hcKer, hcSq⟩ :=
    exists_mem_sum_sq_ne_zero_of_finrank_ge_three
      (LinearMap.ker (twoRowRelationMap A))
      (finrank_ker_twoRowRelationMap_ge_three A)
  exact ⟨c, hcKer, hcSq⟩

/-- Evaluate the two tagged linear cofactor rows in an arbitrary real
algebra. -/
def evaluatedQuadraticCofactorMatrix
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (rho₁ : Form 1 →ₗ[ℝ] R)
    (a : Fin 5 → Fin 2 → Form 1) : Fin 5 → Fin 2 → R :=
  fun i j ↦ rho₁ (a i j)

/-- The local nonisotropic relation theorem specialized to evaluated
quadratic cofactors. -/
theorem exists_nonisotropic_evaluatedQuadraticCofactorRelation
    {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K)
    (a : Fin 5 → Fin 2 → Form 1) :
    ∃ c : Fin 5 → K,
      twoRowRelationMap (evaluatedQuadraticCofactorMatrix rho₁ a) c = 0 ∧
        coefficientSumSq c ≠ 0 :=
  exists_nonisotropic_twoRowRelation
    (evaluatedQuadraticCofactorMatrix rho₁ a)

end TernarySextic
