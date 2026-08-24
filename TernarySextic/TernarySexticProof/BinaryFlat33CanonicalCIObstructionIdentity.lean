import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIQuarticFactor
import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuadraticCorrection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The scalar-pivot identity behind the canonical CI obstruction

This file records the unconditional polynomial identity which reduces the
degree-six factor-product obstruction to a degree-five product of the scalar
pivot quadrics.  It isolates the remaining input needed for the quartic-defect
factorization: the degree-five product must be shown to lie in the degree-five
piece of the complete-intersection ideal `(e,g)`.
-/

/-- The basic scalar-pivot identity.  If `u i = e * a i + c i * g`, then the
degree-six product of `u` with arbitrary cubic coefficients is, after
multiplication by the pivot scalar, the sum of the pivot-quadratic product
times `e` and a multiple of the scalar-row product. -/
theorem binaryFlat33_scalarPivot_factorProduct_identity
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5, u i = formMul e (a i) + c i • g)
    (k : Fin 5) (v : Fin 5 → Form 3) :
    c k • indexedFormMulMap (b := 3) u v =
      formMul e
          (indexedFormMulMap (b := 3)
            (flat33ScalarPivotQuadrics a c k) v) +
        formMul (u k) (∑ i : Fin 5, c i • v i) := by
  apply Subtype.ext
  simp only [indexedFormMulMap_apply, flat33ScalarPivotQuadrics,
    Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_add, formMul_val,
    MvPolynomial.smul_eq_C_mul]
  have huk := congrArg Subtype.val (hdecomp k)
  simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul] at huk
  rw [huk]
  simp only [Submodule.coe_sub, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  have hui := congrArg Subtype.val (hdecomp i)
  simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul] at hui
  rw [hui]
  ring

/-- The scalar-row equation says that the corresponding scalar-weighted
sum of arbitrary cubic lifts lies in the cubic flat kernel. -/
theorem binaryFlat33_scalarRow_cubicSum_mem_flatRhoThreeKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d) :
    (∑ i : Fin 5, c i • v i) ∈ LinearMap.ker (flatRhoThree hflat) := by
  have hdRows := LinearMap.mem_ker.mp hd
  have hdScalar := congrFun hdRows 1
  change (∑ i : Fin 5,
    d i * flatRhoOne hflat (c i • ell)) = 0 at hdScalar
  have hdScalarAlg : (∑ i : Fin 5,
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * d i) = 0 := by
    simpa only [map_smul, flatRhoOne_ell, Algebra.smul_def,
      mul_one, mul_comm] using hdScalar
  have hdScalar' : (∑ i : Fin 5, c i • d i) = 0 := by
    simpa only [Algebra.smul_def] using hdScalarAlg
  rw [LinearMap.mem_ker]
  change flatRhoThree hflat (∑ i : Fin 5, c i • v i) = 0
  rw [map_sum]
  simp_rw [map_smul]
  change (∑ i : Fin 5, c i • (flatRhoThreeVector hflat v) i) = 0
  rw [hv]
  exact hdScalar'

/-- Modulo `L * ker(rho₃)`, the degree-six product obstruction is the
`e`-multiple of the degree-five scalar-pivot-quadratic product, up to the
nonzero scalar chosen at the pivot.  No complete-intersection membership
claim is used here. -/
theorem binaryFlat33_scalarPivot_factorProduct_quotient_identity
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (k : Fin 5)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d) :
    let J := submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))
    c k • J.mkQ
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu) v) =
      J.mkQ (formMul (a := 1) (b := 5) e
        (indexedFormMulMap (b := 3)
          (flat33ScalarPivotQuadrics a c k) v)) := by
  dsimp only
  let C : Form 3 := ∑ i : Fin 5, c i • v i
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  have hC : C ∈ LinearMap.ker (flatRhoThree hflat) := by
    dsimp only [C]
    exact binaryFlat33_scalarRow_cubicSum_mem_flatRhoThreeKernel
      a c d hd v hv
  have huPivot : admissiblePointCubics u hu k ∈
      Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hproduct : formMul (admissiblePointCubics u hu k) C ∈ J := by
    exact formMul_mem_submoduleProduct huPivot hC
  have hid := binaryFlat33_scalarPivot_factorProduct_identity
    (admissiblePointCubics u hu) e g a c hdecomp k v
  change J.mkQ
      (c k • indexedFormMulMap (b := 3)
        (admissiblePointCubics u hu) v) =
    J.mkQ (formMul (a := 1) (b := 5) e
      (indexedFormMulMap (b := 3)
        (flat33ScalarPivotQuadrics a c k) v))
  apply (Submodule.Quotient.eq J).2
  rw [hid]
  simpa only [add_sub_cancel_left] using hproduct

/-- Once the degree-five pivot product has been divided in the canonical
complete intersection, the degree-six obstruction has an explicit quartic
representative.  The representative is
`c k⁻¹ f - c k⁻² (a k)h` when the degree-five product is `e f + g h`.
This theorem is the purely algebraic transport step; the separate remaining
input is that the degree-five product admits the displayed decomposition. -/
theorem exists_binaryFlat33CanonicalPivotQuarticRepresentative_of_degreeFiveDecomposition
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (k : Fin 5) (hc : c k ≠ 0)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d)
    (f : Form 4) (h : Form 2)
    (hdegreeFive :
      indexedFormMulMap (b := 3) (flat33ScalarPivotQuadrics a c k) v =
        formMul e f + formMul g h) :
    ∃ phi : Form 4,
      let J := submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))
      J.mkQ (indexedFormMulMap (b := 3)
          (admissiblePointCubics u hu) v) =
        binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e phi := by
  let t : ℝ := c k
  let F : Form 6 := indexedFormMulMap (b := 3)
    (admissiblePointCubics u hu) v
  let P : Form 5 := indexedFormMulMap (b := 3)
    (flat33ScalarPivotQuadrics a c k) v
  let phi : Form 4 := t⁻¹ • f - (t⁻¹) ^ 2 • formMul (a k) h
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  refine ⟨phi, ?_⟩
  dsimp only
  have hehCI : formMul e h ∈
      binaryFlat33CompleteIntersectionCubicSpace e g := by
    apply Submodule.mem_sup_left
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self e) (Submodule.mem_top)
  have hehK : formMul e h ∈ LinearMap.ker (flatRhoThree hflat) := by
    rw [hK]
    exact hehCI
  have huPivot : admissiblePointCubics u hu k ∈
      Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hu_eh_mem :
      formMul (admissiblePointCubics u hu k) (formMul e h) ∈ J :=
    formMul_mem_submoduleProduct huPivot hehK
  have hbase := binaryFlat33_scalarPivot_factorProduct_quotient_identity
    hu ell hflat e g a c hdecomp k d hd v hv
  change t • J.mkQ F = J.mkQ (formMul (a := 1) (b := 5) e P) at hbase
  have hsecond : J.mkQ (formMul (a := 1) (b := 5) e P) =
      t • J.mkQ (formMul (a := 2) (b := 4) (formMul e e) phi) := by
    rw [← map_smul]
    apply (Submodule.Quotient.eq J).2
    have heq :
        formMul (a := 1) (b := 5) e P -
            t • formMul (formMul e e) phi =
          t⁻¹ • formMul (admissiblePointCubics u hu k) (formMul e h) := by
      apply Subtype.ext
      have huK := congrArg Subtype.val (hdecomp k)
      have hP := congrArg Subtype.val hdegreeFive
      simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul] at huK hP
      simp only [P, phi, t, formMul_val, Submodule.coe_sub,
        Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      rw [hP, huK]
      have ht : (c k)⁻¹ * c k = 1 := inv_mul_cancel₀ hc
      have htC : (MvPolynomial.C (c k)⁻¹ : Poly) *
          MvPolynomial.C (c k) = 1 := by
        rw [← map_mul, ht, map_one]
      have htC' : (MvPolynomial.C (c k) : Poly) *
          MvPolynomial.C (c k)⁻¹ = 1 := by
        rw [mul_comm, htC]
      have htInvSqC : (MvPolynomial.C (c k) : Poly) *
          MvPolynomial.C ((c k)⁻¹ ^ 2) =
            MvPolynomial.C (c k)⁻¹ := by
        rw [← map_mul]
        congr 1
        field_simp
      linear_combination
        -(e.1 * g.1 * h.1 + e.1 ^ 2 * f.1) * htC' +
          (e.1 ^ 2 * h.1 * (a k).1) * htInvSqC
    rw [heq]
    exact J.smul_mem _ hu_eh_mem
  have hscaled : t • J.mkQ F =
      t • J.mkQ (formMul (a := 2) (b := 4) (formMul e e) phi) :=
    hbase.trans hsecond
  have hcancel := smul_right_injective
    (EssentialFlat33SelectedFactorKernelQuotient hu ell hflat)
    (show t ≠ 0 from hc) hscaled
  change J.mkQ F =
    J.mkQ ((formMulLeft (b := 4) (formMul e e)) phi)
  simpa only [formMulLeft_apply] using hcancel

end TernarySextic
