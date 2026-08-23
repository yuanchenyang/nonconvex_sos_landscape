import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuadraticCorrection
import TernarySextic.TernarySexticProof.FlatCubicSyzygyGlobalLifting

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! # The binary `(3,3)` degree-five correction cokernel

The scalar-pivot reduction leaves one row of five quadrics.  This file
expresses its remaining degree-five correction assertion as equality of two
explicit kernel images, and hence as a finite-dimensional rank equality.
-/

/-- Evaluate a cubic coefficient vector against a row of quadrics in the
flat operator algebra. -/
def flatQuadraticProductEvaluationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) :
    (Fin 5 → Form 3) →ₗ[ℝ] FlatOperatorAlgebra hflat where
  toFun v := ∑ i : Fin 5,
    flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)
  map_add' := by
    intro v w
    simp only [Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [Pi.smul_apply, map_smul, Algebra.smul_def]
    change (∑ i : Fin 5,
        algebraMap ℝ (FlatOperatorAlgebra hflat) r *
          flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) r *
        ∑ i : Fin 5,
          flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

@[simp] theorem flatQuadraticProductEvaluationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) (v : Fin 5 → Form 3) :
    flatQuadraticProductEvaluationMap hflat q v =
      ∑ i : Fin 5,
        flatRhoThree hflat (v i) * flatRhoTwo hflat (q i) := rfl

/-- Coefficient vectors vanishing in the flat algebra automatically satisfy
the evaluated quadratic relation. -/
theorem ker_flatRhoThreeVector_le_ker_flatQuadraticProductEvaluationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) :
    LinearMap.ker (flatRhoThreeVector hflat) ≤
      LinearMap.ker (flatQuadraticProductEvaluationMap hflat q) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  change (∑ i : Fin 5,
    flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)) = 0
  have hi : ∀ i : Fin 5, flatRhoThree hflat (v i) = 0 := by
    intro i
    exact congrFun hv i
  apply Finset.sum_eq_zero
  intro i _hi
  rw [hi i]
  exact zero_mul _

/-- Exact image-equality form of the degree-five correction assertion. -/
theorem flatQuadraticDegreeFiveCorrection_iff_kernelImage_eq
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) :
    HasFlatQuadraticDegreeFiveCorrection hflat q ↔
      (LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3) q) =
        (LinearMap.ker
            (flatQuadraticProductEvaluationMap hflat q)).map
          (indexedFormMulMap (b := 3) q) := by
  simpa only [HasFlatQuadraticDegreeFiveCorrection,
      flatQuadraticProductEvaluationMap_apply, LinearMap.mem_ker] using
    (forall_ker_exists_same_image_iff_map_eq
      (indexedFormMulMap (b := 3) q)
      (flatQuadraticProductEvaluationMap hflat q)
      (LinearMap.ker (flatRhoThreeVector hflat))
      (ker_flatRhoThreeVector_le_ker_flatQuadraticProductEvaluationMap
        hflat q))

/-- Numerical form of the same binary degree-five cokernel obstruction. -/
theorem flatQuadraticDegreeFiveCorrection_iff_finrank_eq
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) :
    HasFlatQuadraticDegreeFiveCorrection hflat q ↔
      Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3) q)) =
        Module.finrank ℝ
          ((LinearMap.ker
              (flatQuadraticProductEvaluationMap hflat q)).map
            (indexedFormMulMap (b := 3) q)) := by
  rw [flatQuadraticDegreeFiveCorrection_iff_kernelImage_eq]
  constructor
  · intro heq
    rw [heq]
  · intro hdim
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.map_mono
        (ker_flatRhoThreeVector_le_ker_flatQuadraticProductEvaluationMap
          hflat q))
      hdim

end TernarySextic
