import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIScalarFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The scalar binary `(3,3)` obstruction

Before imposing the three fixed flat-basis multipliers, there is one
intrinsic scalar factor-product obstruction.  The canonical degree-five
evaluation theorem and the explicit pivot division show that its range is
contained in the two-dimensional quartic defect.
-/

/-- Factor-product obstruction after multiplying every flat coefficient by
one fixed element `tau` of the flat operator algebra. -/
def binaryFlat33ScalarFactorProductObstructionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (tau : FlatOperatorAlgebra hflat) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let lift := flatRhoThreeVectorSection hflat
  {
    toFun := fun d ↦ J.mkQ (T (lift (fun i ↦ tau * d i)))
    map_add' := by
      intro d z
      have hvec : (fun i ↦ tau * (d + z) i) =
          (fun i ↦ tau * d i) + (fun i ↦ tau * z i) := by
        funext i
        simp only [Pi.add_apply, mul_add]
      rw [hvec, map_add, map_add, map_add]
    map_smul' := by
      intro r d
      have hvec : (fun i ↦ tau * (r • d) i) =
          r • (fun i ↦ tau * d i) := by
        funext i
        change tau *
            (algebraMap ℝ (FlatOperatorAlgebra hflat) r * d i) =
          algebraMap ℝ (FlatOperatorAlgebra hflat) r * (tau * d i)
        calc
          _ = (tau * algebraMap ℝ (FlatOperatorAlgebra hflat) r) * d i :=
            (mul_assoc _ _ _).symm
          _ = (algebraMap ℝ (FlatOperatorAlgebra hflat) r * tau) * d i := by
            rw [mul_comm tau]
          _ = _ := mul_assoc _ _ _
      rw [hvec, map_smul, map_smul, map_smul]
      rfl
  }

/-- Restriction of the scalar obstruction to the local cofactor-relation
space. -/
def binaryFlat33ScalarLocalObstructionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (tau : FlatOperatorAlgebra hflat) :
    binaryFlat33LocalCofactorRelationSpace hflat a c m →ₗ[ℝ]
      EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  (binaryFlat33ScalarFactorProductObstructionMap
    hu ell hflat tau).comp
      (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype

/-- Under the canonical complete-intersection equalities, the scalar local
obstruction has range contained in the concrete defect map at any chosen
nonzero pivot. -/
theorem range_binaryFlat33ScalarLocalObstructionMap_le_permutedPivotDefect
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (tau : FlatOperatorAlgebra hflat)
    (hexact : ∀ z : binaryFlat33LocalCofactorRelationSpace hflat a c m,
      (fun i ↦ tau * z.1 i) ∈
        LinearMap.ker (flat33CofactorRelationMap a c))
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0) :
    LinearMap.range (binaryFlat33ScalarLocalObstructionMap
        hu ell hflat a c m tau) ≤
      LinearMap.range
        (binaryFlat33CanonicalPermutedPivotQuarticDefectMap
          hu ell hflat e g a c sigma hdecomp hK) := by
  rintro y ⟨z, rfl⟩
  let d : Fin 5 → FlatOperatorAlgebra hflat := fun i ↦ tau * z.1 i
  let v : Fin 5 → Form 3 := flatRhoThreeVectorSection hflat d
  have hv : flatRhoThreeVector hflat v = d :=
    flatRhoThreeVector_section_apply hflat d
  have hraw :=
    binaryFlat33_exactCofactorLift_factorProductClass_mem_canonicalRawMap_range
      hu ell hflat h2 e g he hg a c hdecomp hK1 hK
        (sigma 4) hc d (hexact z) v hv
  obtain ⟨f, hf⟩ := hraw
  refine ⟨(submoduleProduct
      (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
      (⊤ : Submodule ℝ (Form 2))).mkQ f, ?_⟩
  change binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e f = _
  rw [hf]
  rfl

/-- Consequently every exact scalar-local obstruction has rank at most
two. -/
theorem finrank_range_binaryFlat33ScalarLocalObstructionMap_le_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (tau : FlatOperatorAlgebra hflat)
    (hexact : ∀ z : binaryFlat33LocalCofactorRelationSpace hflat a c m,
      (fun i ↦ tau * z.1 i) ∈
        LinearMap.ker (flat33CofactorRelationMap a c))
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0) :
    Module.finrank ℝ
      (LinearMap.range (binaryFlat33ScalarLocalObstructionMap
        hu ell hflat a c m tau)) ≤ 2 := by
  exact (Submodule.finrank_mono
      (range_binaryFlat33ScalarLocalObstructionMap_le_permutedPivotDefect
        hu ell hflat h2 e g he hg hK1 hK a c hdecomp m tau
          hexact sigma hc)).trans
    (finrank_range_binaryFlat33CanonicalPermutedPivotQuarticDefectMap_le_two
      hu hli ell hflat e g a c sigma hc hdecomp hK)

end TernarySextic
