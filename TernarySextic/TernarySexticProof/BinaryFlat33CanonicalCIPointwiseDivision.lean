import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIObstructionIdentity
import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIQuarticFactorPermutation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Pointwise complete-intersection division at a scalar pivot

The scalar-pivot identity first reduces the degree-six class to `e * P`,
where `P` is a degree-five pivot-quadratic product.  If `P` belongs to the
degree-five complete-intersection piece `e S₄ + g S₂`, a second elementary
pivot calculation places the original class in the range of multiplication
by `e²`.  This is the concrete Koszul division used by the obstruction-rank
argument.
-/

/-- Pointwise form of the second pivot division.  The hypothesis `hP` is
exactly what the homogeneous-evaluation kernel calculation supplies. -/
theorem binaryFlat33_factorProduct_class_mem_canonicalRawMap_range_of_degreeFiveCI
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (k : Fin 5) (hk : c k ≠ 0)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d)
    (hP : indexedFormMulMap (b := 3)
        (flat33ScalarPivotQuadrics a c k) v ∈
      LinearMap.range (formMulLeft (b := 4) e) ⊔
        LinearMap.range (formMulLeft (b := 2) g)) :
    (submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))).mkQ
        (indexedFormMulMap (b := 3)
          (admissiblePointCubics u hu) v) ∈
      LinearMap.range
        (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e) := by
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let P : Form 5 := indexedFormMulMap (b := 3)
    (flat33ScalarPivotQuadrics a c k) v
  obtain ⟨ef, hef, gq, hgq, hsum⟩ := Submodule.mem_sup.mp hP
  obtain ⟨f, rfl⟩ := hef
  obtain ⟨q, rfl⟩ := hgq
  have hPdecomp : formMul e f + formMul g q = P := hsum
  let F : Form 6 := indexedFormMulMap (b := 3)
    (admissiblePointCubics u hu) v
  have hquot := binaryFlat33_scalarPivot_factorProduct_quotient_identity
    hu ell hflat e g a c hdecomp k d hd v hv
  dsimp only at hquot
  change c k • J.mkQ F =
    J.mkQ (formMul (a := 1) (b := 5) e P) at hquot
  let r : Form 4 := c k • f - formMul (a k) q
  have hpoly : c k • formMul (a := 1) (b := 5) e P =
      formMul (formMul e e) r +
        formMul (admissiblePointCubics u hu k) (formMul e q) := by
    apply Subtype.ext
    have hPval := congrArg Subtype.val hPdecomp
    have huk := congrArg Subtype.val (hdecomp k)
    dsimp only [P, r]
    simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_sub, MvPolynomial.smul_eq_C_mul] at hPval huk ⊢
    rw [← hPval, huk]
    ring
  have heqKernel : formMul e q ∈ LinearMap.ker (flatRhoThree hflat) := by
    rw [hK]
    apply Submodule.mem_sup_left
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self e) Submodule.mem_top
  have huPivot : admissiblePointCubics u hu k ∈
      Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hkill : formMul (admissiblePointCubics u hu k) (formMul e q) ∈ J :=
    formMul_mem_submoduleProduct huPivot heqKernel
  have hkillZero : J.mkQ
      (formMul (admissiblePointCubics u hu k) (formMul e q)) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr hkill
  have hscaled : (c k * c k) • J.mkQ F =
      binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e r := by
    calc
      (c k * c k) • J.mkQ F = c k • (c k • J.mkQ F) := by
        rw [mul_smul]
      _ = c k • J.mkQ (formMul (a := 1) (b := 5) e P) := by
        rw [hquot]
      _ = J.mkQ (c k • formMul (a := 1) (b := 5) e P) := by
        rw [map_smul]
      _ = J.mkQ (formMul (a := 2) (b := 4) (formMul e e) r +
          formMul (admissiblePointCubics u hu k) (formMul e q)) := by
        rw [hpoly]
      _ = J.mkQ (formMul (a := 2) (b := 4) (formMul e e) r) := by
        rw [map_add, hkillZero, add_zero]
      _ = binaryFlat33CanonicalPivotQuarticRawMap
          hu ell hflat e r := rfl
  refine ⟨(c k * c k)⁻¹ • r, ?_⟩
  change binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e
      ((c k * c k)⁻¹ • r) = J.mkQ F
  rw [map_smul, ← hscaled]
  calc
    (c k * c k)⁻¹ • ((c k * c k) • J.mkQ F) =
        ((c k * c k)⁻¹ * (c k * c k)) • J.mkQ F := by
      rw [smul_smul]
    _ = J.mkQ F := by
      rw [inv_mul_cancel₀ (mul_ne_zero hk hk), one_smul]

end TernarySextic
