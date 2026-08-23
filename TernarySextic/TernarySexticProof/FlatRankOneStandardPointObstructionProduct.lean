import TernarySextic.TernarySexticProof.FlatRankOneStandardPoint

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Exact product-space description of the standard-point obstruction

The sharp obstruction is not the whole ambient quotient.  It is exactly the
image of the full product space in the quotient by products whose coefficient
vanishes at the point.  This identifies the finite persistence problem with a
degree-six local-generator quotient, without imposing a coarse lower bound on
the full product dimension. -/

/-- The range of the sharp kernel-evaluation obstruction is the image of the
ordinary range of `T` in the quotient by `T (ker E)`. -/
theorem range_rangeKernelEvaluationObstruction_eq_map_range_mkQ
    {K X Y D : Type*}
    [Field K]
    [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    LinearMap.range (rangeKernelEvaluationObstruction T E) =
      (LinearMap.range T).map ((LinearMap.ker E).map T).mkQ := by
  rw [range_rangeKernelEvaluationObstruction_eq_range_kernelEvaluationObstruction,
    kernelEvaluationObstruction_eq_quotientSubmoduleObstruction]
  unfold quotientSubmoduleObstruction
  rw [Submodule.range_liftQ, LinearMap.range_comp]

/-- Dimension of the image of a subspace after quotienting by a contained
subspace.  This is the finite-dimensional dimension formula used by the
degree-six local-generator fiber. -/
theorem finrank_map_mkQ_add_finrank_eq
    {K Y : Type*}
    [Field K]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (N R : Submodule K Y) (hNR : N ≤ R) :
    Module.finrank K (R.map N.mkQ) + Module.finrank K N =
      Module.finrank K R := by
  let f : R →ₗ[K] (Y ⧸ N) := N.mkQ.domRestrict R
  have hrange : LinearMap.range f = R.map N.mkQ := by
    change LinearMap.range (N.mkQ.comp R.subtype) = R.map N.mkQ
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = N.comap R.subtype := by
    dsimp only [f]
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hkerDim : Module.finrank K (LinearMap.ker f) =
      Module.finrank K N := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hNR).finrank_eq
  have hrankNullity := f.finrank_range_add_finrank_ker
  rw [hrange, hkerDim] at hrankNullity
  exact hrankNullity

/-- The sharp obstruction rank plus the dimension of `T (ker E)` is exactly
the dimension of the full image of `T`. -/
theorem finrank_obstruction_add_finrank_map_ker_eq_finrank_range
    {K X Y D : Type*}
    [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    Module.finrank K
        (LinearMap.range (rangeKernelEvaluationObstruction T E)) +
      Module.finrank K ((LinearMap.ker E).map T) =
        Module.finrank K (LinearMap.range T) := by
  rw [range_rangeKernelEvaluationObstruction_eq_map_range_mkQ]
  exact finrank_map_mkQ_add_finrank_eq
    ((LinearMap.ker E).map T) (LinearMap.range T)
    (Submodule.map_mono (show LinearMap.ker E ≤ ⊤ from le_top) |>.trans_eq
      (Submodule.map_top T))

/-- Coefficient vectors vanishing at the standard point produce exactly the
products of the cubic span with the cubic point ideal. -/
theorem map_standardPointCoefficientKernel_eq_product
    (q : Fin 5 → Form 3) :
    (LinearMap.ker standardPointEvaluationVector).map
        (indexedFormMulMap (b := 3) q) =
      submoduleProduct (Submodule.span ℝ (Set.range q))
        (LinearMap.ker (standardPointEvaluation 3)) := by
  rw [ker_standardPointEvaluationVector_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct q
    (LinearMap.ker (standardPointEvaluation 3))

/-- Allowing arbitrary cubic coefficients produces the full degree-six
product of the cubic generator span. -/
theorem range_indexedCubicMulMap_eq_product
    (q : Fin 5 → Form 3) :
    LinearMap.range (indexedFormMulMap (b := 3) q) =
      submoduleProduct (Submodule.span ℝ (Set.range q))
        (⊤ : Submodule ℝ (Form 3)) := by
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  simp only [Submodule.pi_top, Submodule.map_top]

/-- Exact standard-point form: the sharp obstruction is the degree-six
product space modulo the products whose coefficient lies in the point ideal.
The `map` on the right is the finite-dimensional local-generator fiber. -/
theorem finrank_range_standardPointObstruction_eq_productFiber
    (q : Fin 5 → Form 3) :
    Module.finrank ℝ (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 3) q)
          standardPointEvaluationVector)) =
      Module.finrank ℝ
        ((submoduleProduct (Submodule.span ℝ (Set.range q))
          (⊤ : Submodule ℝ (Form 3))).map
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (LinearMap.ker (standardPointEvaluation 3))).mkQ) := by
  rw [range_rangeKernelEvaluationObstruction_eq_map_range_mkQ,
    range_indexedCubicMulMap_eq_product,
    map_standardPointCoefficientKernel_eq_product]

/-- Exact degree-six dimension identity behind obstruction persistence.  The
first summand counts surviving local generators; the second is the part of
the product generated with coefficients vanishing at the standard point. -/
theorem finrank_standardPointObstruction_add_pointProduct_eq_fullProduct
    (q : Fin 5 → Form 3) :
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3) q)
            standardPointEvaluationVector)) +
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (LinearMap.ker (standardPointEvaluation 3))) =
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (⊤ : Submodule ℝ (Form 3))) := by
  have h := finrank_obstruction_add_finrank_map_ker_eq_finrank_range
    (indexedFormMulMap (b := 3) q) standardPointEvaluationVector
  have hpoint := congrArg
    (fun N : Submodule ℝ (Form (3 + 3)) ↦ Module.finrank ℝ N)
    (map_standardPointCoefficientKernel_eq_product q)
  have hfull := congrArg
    (fun N : Submodule ℝ (Form (3 + 3)) ↦ Module.finrank ℝ N)
    (range_indexedCubicMulMap_eq_product q)
  change Module.finrank ℝ
      ((LinearMap.ker standardPointEvaluationVector).map
        (indexedFormMulMap (b := 3) q)) =
    Module.finrank ℝ
      (submoduleProduct (Submodule.span ℝ (Set.range q))
        (LinearMap.ker (standardPointEvaluation 3))) at hpoint
  change Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 3) q)) =
    Module.finrank ℝ
      (submoduleProduct (Submodule.span ℝ (Set.range q))
        (⊤ : Submodule ℝ (Form 3))) at hfull
  omega

/-- Thus the rank-five hypothesis in obstruction persistence is exactly a
five-dimensional degree step from point-ideal coefficients to all cubic
coefficients. -/
theorem standardPointObstruction_finrank_eq_five_iff_product_step_eq_five
    (q : Fin 5 → Form 3) :
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3) q)
            standardPointEvaluationVector)) = 5 ↔
      Module.finrank ℝ
          (submoduleProduct (Submodule.span ℝ (Set.range q))
            (⊤ : Submodule ℝ (Form 3))) =
        Module.finrank ℝ
          (submoduleProduct (Submodule.span ℝ (Set.range q))
            (LinearMap.ker (standardPointEvaluation 3))) + 5 := by
  have hdim :=
    finrank_standardPointObstruction_add_pointProduct_eq_fullProduct q
  omega

/-- The degree-six local-generator step is always at most five.  Obstruction
persistence is precisely the classification of its equality case. -/
theorem finrank_fullProduct_le_finrank_pointProduct_add_five
    (q : Fin 5 → Form 3) :
    Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (⊤ : Submodule ℝ (Form 3))) ≤
      Module.finrank ℝ
          (submoduleProduct (Submodule.span ℝ (Set.range q))
            (LinearMap.ker (standardPointEvaluation 3))) + 5 := by
  let O := rangeKernelEvaluationObstruction
    (indexedFormMulMap (b := 3) q) standardPointEvaluationVector
  have hO := LinearMap.finrank_range_le O
  have hO5 : Module.finrank ℝ (LinearMap.range O) ≤ 5 := by
    simpa [O, finrank_range_standardPointEvaluationVector_eq_five] using hO
  have hdim :=
    finrank_standardPointObstruction_add_pointProduct_eq_fullProduct q
  change Module.finrank ℝ (LinearMap.range O) +
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (LinearMap.ker (standardPointEvaluation 3))) =
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (⊤ : Submodule ℝ (Form 3))) at hdim
  omega

end TernarySextic
