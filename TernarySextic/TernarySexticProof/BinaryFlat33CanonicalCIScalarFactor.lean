import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalDegreeFiveEvaluation
import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIPointwiseDivision

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The scalar canonical CI obstruction factor

This module joins the homogeneous degree-five evaluation theorem to the
pointwise pivot division.  It is the direct bridge from an exact flat
cofactor relation, represented by arbitrary cubic lifts, to the range of the
canonical quartic raw map.
-/

/-- Every cubic lift of an exact two-row cofactor relation has degree-six
factor-product class in the canonical quartic range. -/
theorem binaryFlat33_exactCofactorLift_factorProductClass_mem_canonicalRawMap_range
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (k : Fin 5) (hk : c k ≠ 0)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d) :
    (submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))).mkQ
        (indexedFormMulMap (b := 3)
          (admissiblePointCubics u hu) v) ∈
      LinearMap.range
        (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e) := by
  let q : Fin 5 → Form 2 := flat33ScalarPivotQuadrics a c k
  let P : Form 5 := indexedFormMulMap (b := 3) q v
  have hdq : d ∈ LinearMap.ker (flatQuadraticRelationMap q) := by
    exact scalarPivotVector_mem_flatQuadraticKernel a c k d hd
  have hdqZero := LinearMap.mem_ker.mp hdq
  change (∑ i : Fin 5, d i * flatRhoTwo hflat (q i)) = 0 at hdqZero
  have hEvalZero : flatHomogeneousEvaluation hflat 5 P = 0 := by
    dsimp only [P]
    rw [flatHomogeneousEvaluation_indexedFormMul_three_two]
    have hvAll : ∀ i : Fin 5, flatRhoThree hflat (v i) = d i := by
      intro i
      exact congrFun hv i
    simp_rw [hvAll]
    simpa only [mul_comm] using hdqZero
  have hPker : P ∈ LinearMap.ker
      (flatHomogeneousEvaluation hflat 5) :=
    LinearMap.mem_ker.mpr hEvalZero
  have hPCI : P ∈
      LinearMap.range (formMulLeft (b := 4) e) ⊔
        LinearMap.range (formMulLeft (b := 2) g) := by
    have hPCI' : P ∈
        fixedLinearDegreeFiveBlock e ⊔ fixedCubicDegreeFiveBlock g := by
      rw [← ker_flatHomogeneousEvaluation_five_eq_canonicalCI
        hflat h2 e g he hg hK1 hK]
      exact hPker
    simpa only [fixedLinearDegreeFiveBlock,
      fixedCubicDegreeFiveBlock] using hPCI'
  exact binaryFlat33_factorProduct_class_mem_canonicalRawMap_range_of_degreeFiveCI
    hu ell hflat e g a c hdecomp hK k hk d hd v hv hPCI

end TernarySextic
