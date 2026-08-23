import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationSharpBounds
import TernarySextic.TernarySexticProof.FlatLefschetz44CommonInterpolationCoordinates
import TernarySextic.TernarySexticProof.FlatLefschetz44Common
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankFour
import TernarySextic.TernarySexticProof.GcdFreeApolar55
import TernarySextic.TernarySexticProof.CommonFactor44SyzygyData
import TernarySextic.TernarySexticProof.CommonFactor44NonrealHardLemma

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Endpoint of the common-factor `(2,2,3)` flat `(4,4)` branch.

The five factor cubics are written as `u i = g * w i + r i • c` with `g`
the common linear factor of the canonical quadratic pair, `w i` in the
degree-two part of the cofactor ideal and `c` the complementary cubic.
The two residue bounds (real and nonreal) enter through one abstract
theorem, which is then specialised to the flat operator algebra. -/

section Construction

/-- The complementary cubic lies in the degree-three part of the cofactor
ideal: the normalized relation reads `g * (a0 A0 + a1 A1) = g * c`. -/
theorem flat44Common_cubic_mem_cofactorProduct
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    D.cubic ∈ submoduleProduct
      (Submodule.span ℝ (Set.range D.cofactor))
      (⊤ : Submodule ℝ (Form 2)) := by
  have hrel := R.relation
  rw [mixedGeneratorRelationMap44Common_apply] at hrel
  have hcubic : D.cubic =
      formMul (D.cofactor 0) (R.quadraticCoefficient 0) +
        formMul (D.cofactor 1) (R.quadraticCoefficient 1) := by
    apply formMulLeft_injective (b := 3) D.ell_ne_zero
    apply Subtype.ext
    have h := congrArg Subtype.val hrel
    simp only [D.quadratic_factor, formMul, formMulLeft,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
      Submodule.coe_neg, Submodule.coe_zero] at h ⊢
    linear_combination -h
  rw [hcubic]
  exact Submodule.add_mem _
    (formMul_mem_submoduleProduct (Submodule.subset_span (Set.mem_range_self 0))
      (Submodule.mem_top))
    (formMul_mem_submoduleProduct (Submodule.subset_span (Set.mem_range_self 1))
      (Submodule.mem_top))

/-- The complementary cubic is not a multiple of the common factor. -/
theorem flat44Common_cubic_ne_formMul
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda)
    (q : Form 2) : D.cubic ≠ formMul D.ell q := by
  intro hq
  apply flat44Common_cubic_not_dvd_factor D hnoCommon
  refine ⟨homogenizeForm q, ?_⟩
  rw [hq, homogenizeForm_formMul]

/-- Package the common-factor generator and coordinate data at a gcd-free
first-order critical point into the syzygy data. -/
def commonFactor44SyzygyData
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (huLI : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    (D : Flat44CommonGeneratorData (residualFunctional B p u) h2)
    (R : Flat44CommonNormalizedRelationData (residualFunctional B p u) h2 D)
    (C : Flat44CommonFactorCoordinateData D u hu) :
    CommonFactor44SyzygyData where
  g := D.ell
  g_ne_zero := D.ell_ne_zero
  a := D.cofactor
  a_linearIndependent := D.cofactor_linearIndependent
  c := D.cubic
  c_not_dvd := flat44Common_cubic_ne_formMul D
    (no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree)
  u := admissiblePointCubics u hu
  u_linearIndependent := admissiblePointCubics_linearIndependent hu huLI
  w i := linearPairProductMap D.cofactor (C.pairCoefficient i)
  r := C.cubicCoefficient
  r_ne_zero := C.cubicCoefficient_ne_zero hgcdFree
  u_eq := by
    intro i
    rw [C.factorCoordinates i]
    apply Subtype.ext
    simp only [quadraticPairProductMap_apply, linearPairProductMap_apply,
      D.quadratic_factor, formMul, Submodule.coe_add, Submodule.coe_smul]
    ring
  w_mem := by
    intro i
    rw [linearPairProductMap_apply]
    exact Submodule.add_mem _
      (formMul_mem_submoduleProduct (Submodule.subset_span (Set.mem_range_self 0))
        Submodule.mem_top)
      (formMul_mem_submoduleProduct (Submodule.subset_span (Set.mem_range_self 1))
        Submodule.mem_top)
  c_mem := flat44Common_cubic_mem_cofactorProduct D R

end Construction

section Abstract

universe u

/-- Abstract finite-algebra version of the common-factor residue
calculation.  The two residue bounds are supplied as hypotheses: at a
real residue (two-dimensional kernel of the degree-one evaluation) the
evaluated syzygy span is nonzero; at a nonreal residue (kernel spanned by
the common factor) it has dimension at least three. -/
theorem hasSharpResidueBounds_of_commonFactor44
    {R : Type u} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (rhoOne : Form 1 →ₗ[ℝ] R) (rhoTwo : Form 2 →ₗ[ℝ] R)
    (ell : Form 1) (hell : rhoOne ell = 1)
    (hmul : ∀ f g : Form 1,
      rhoTwo (formMul f g) = rhoOne f * rhoOne g)
    (hrhoTwo : Function.Surjective rhoTwo)
    (D : CommonFactor44SyzygyData)
    (hqZero : ∀ j : Fin 2, rhoTwo (formMul D.g (D.a j)) = 0)
    (hreal : ∀ {K : Type u} [Field K] [Algebra ℝ K]
      (rho₁ : Form 1 →ₗ[ℝ] K),
      Module.finrank ℝ (LinearMap.ker rho₁) = 2 →
        evaluatedLinearSyzygySpan rho₁ D.u ≠ ⊥)
    (hnonreal : ∀ {K : Type u} [Field K] [Algebra ℝ K]
      [FiniteDimensional ℝ K], Module.finrank ℝ K = 2 →
      ∀ (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K),
        (∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g) →
        Function.Surjective rho₁ →
        LinearMap.ker rho₁ = ℝ ∙ D.g →
        3 ≤ Module.finrank K (evaluatedLinearSyzygySpan rho₁ D.u)) :
    HasSharpNonisotropicResidueBounds
      (fun m ↦ residueSpanOfGenerators
        (fun s : LinearMap.ker (indexedFormMulMap (b := 1) D.u) ↦
          fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m) := by
  intro m
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  let rho₁ : Form 1 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoOne
  let rho₂ : Form 2 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoTwo
  have hrho₂ : Function.Surjective rho₂ := by
    intro z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, hf⟩ := hrhoTwo r
    refine ⟨f, ?_⟩
    change Ideal.Quotient.mk m.asIdeal (rhoTwo f) = z
    rw [hf, hr]
  have hrhoEll : rho₁ ell = 1 := by
    change Ideal.Quotient.mk m.asIdeal (rhoOne ell) = 1
    rw [hell, map_one]
  have hrhoMul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g := by
    intro f g
    change Ideal.Quotient.mk m.asIdeal (rhoTwo (formMul f g)) =
      Ideal.Quotient.mk m.asIdeal (rhoOne f) *
        Ideal.Quotient.mk m.asIdeal (rhoOne g)
    rw [hmul, map_mul]
  have hrho₁ : Function.Surjective rho₁ :=
    formOneEvaluation_surjective_of_quadraticProducts
      rho₁ rho₂ ell hrhoEll hrhoMul hrho₂
  have hresidueSpan : residueSpanOfGenerators
      (fun s : LinearMap.ker (indexedFormMulMap (b := 1) D.u) ↦
        fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m =
      evaluatedLinearSyzygySpan rho₁ D.u := by
    rfl
  change residueSpanOfGenerators
      (fun s : LinearMap.ker (indexedFormMulMap (b := 1) D.u) ↦
        fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m ≠ ⊥ ∧ _
  rw [hresidueSpan]
  constructor
  · rcases finiteRealField_finrank_eq_one_or_two (K := R ⧸ m.asIdeal)
      with hK | hK
    · apply hreal rho₁
      have hrank := rho₁.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hrho₁, finrank_top, hK,
        finrank_form_one] at hrank
      omega
    · have hqKer : ∀ j : Fin 2,
          formMul D.g (D.a j) ∈ LinearMap.ker rho₂ := by
        intro j
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk m.asIdeal (rhoTwo (formMul D.g (D.a j))) = 0
        rw [hqZero j]
        rfl
      have hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g :=
        ker_formOneEvaluation_eq_commonQuadraticFactorLine_of_nonreal
          rho₁ rho₂ hrhoMul hrho₁ hK (fun j ↦ formMul D.g (D.a j))
          D.g D.a D.g_ne_zero D.a_linearIndependent (fun _ ↦ rfl) hqKer
      have h3 := hnonreal hK rho₁ rho₂ hrhoMul hrho₁ hgKer
      intro hbot
      rw [hbot, finrank_bot] at h3
      omega
  · intro hnotOne
    have hK := finiteRealField_finrank_eq_two_of_ne_one hnotOne
    have hqKer : ∀ j : Fin 2,
        formMul D.g (D.a j) ∈ LinearMap.ker rho₂ := by
      intro j
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk m.asIdeal (rhoTwo (formMul D.g (D.a j))) = 0
      rw [hqZero j]
      rfl
    have hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g :=
      ker_formOneEvaluation_eq_commonQuadraticFactorLine_of_nonreal
        rho₁ rho₂ hrhoMul hrho₁ hK (fun j ↦ formMul D.g (D.a j))
        D.g D.a D.g_ne_zero D.a_linearIndependent (fun _ ↦ rfl) hqKer
    exact hnonreal hK rho₁ rho₂ hrhoMul hrho₁ hgKer

end Abstract

section Endpoint

/-- The real-residue bound, stated for every syzygy datum. -/
def CommonFactor44RealResidueBound : Prop :=
  ∀ (D : CommonFactor44SyzygyData) {K : Type} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K),
    Module.finrank ℝ (LinearMap.ker rho₁) = 2 →
      evaluatedLinearSyzygySpan rho₁ D.u ≠ ⊥

/-- The nonreal-residue bound, stated for every syzygy datum. -/
def CommonFactor44NonrealResidueBound : Prop :=
  ∀ (D : CommonFactor44SyzygyData) {K : Type} [Field K] [Algebra ℝ K]
    [FiniteDimensional ℝ K], Module.finrank ℝ K = 2 →
    ∀ (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K),
      (∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g) →
      Function.Surjective rho₁ →
      LinearMap.ker rho₁ = ℝ ∙ D.g →
      3 ≤ Module.finrank K (evaluatedLinearSyzygySpan rho₁ D.u)

/-- Sharp residue bounds for the honest linear-syzygy generator residue
spans of the flat operator algebra in the common-factor branch. -/
theorem hasSharpFlatLinearSyzygyGeneratorResidueBounds_of_commonFactor44
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (huLI : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    (D : Flat44CommonGeneratorData (residualFunctional B p u) h2)
    (R : Flat44CommonNormalizedRelationData (residualFunctional B p u) h2 D)
    (C : Flat44CommonFactorCoordinateData D u hu)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hreal : CommonFactor44RealResidueBound)
    (hnonreal : CommonFactor44NonrealResidueBound) :
    ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
        d ∈ flatLinearSyzygyGeneratorResidueSpan hflat u hu m ∧
          coefficientSumSq d ≠ 0 := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  let S := commonFactor44SyzygyData hu hfocp huLI hgcdFree D R C
  have hqZero : ∀ j : Fin 2, flatRhoTwo hflat (formMul S.g (S.a j)) = 0 := by
    intro j
    change flatRhoTwo hflat (formMul D.ell (D.cofactor j)) = 0
    rw [← D.quadratic_factor j]
    exact (flatRhoTwo_eq_zero_iff hflat _).2
      (degreeTwoApolarQuadrics44_mem (residualFunctional B p u) h2 j)
  have hbounds :=
    @hasSharpResidueBounds_of_commonFactor44
      (FlatOperatorAlgebra hflat) commRingR algebraR finiteR
      (flatRhoOne hflat) (flatRhoTwo hflat) ell
      (flatRhoOne_ell hflat) (flatRhoTwo_formMul hflat)
      (flatRhoTwo_surjective hflat) S hqZero
      (fun {K} _ _ rho₁ hker ↦ hreal S rho₁ hker)
      (fun {K} _ _ _ hK rho₁ rho₂ hmul hrho₁ hgKer ↦
        hnonreal S hK rho₁ rho₂ hmul hrho₁ hgKer)
  intro m
  obtain ⟨d, hd, hdSq⟩ :=
    @exists_nonisotropic_of_sharpResidueBounds
      (FlatOperatorAlgebra hflat) commRingR algebraR finiteR _ hbounds m
  exact ⟨d, hd, hdSq⟩

/-- The common-factor `(2,2,3)` branch supplies full flat interpolation
data, given the two residue bounds. -/
theorem commonFactor44FlatInterpolation_of_residueBounds
    (hreal : CommonFactor44RealResidueBound)
    (hnonreal : CommonFactor44NonrealResidueBound) :
    HasCommonFactor44FlatInterpolation := by
  intro B p u hu hfocp huLI hgcdFree h2 h3 hpair
  have hnoCommon := no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree
  obtain ⟨ell, hflat⟩ := exists_flatLefschetzForm_44_commonFactor
    (residualFunctional B p u) h2 h3 hpair hnoCommon
  obtain ⟨D⟩ := exists_flat44CommonGeneratorData
    (residualFunctional B p u) h2 h3 hpair
  obtain ⟨R⟩ := exists_flat44CommonNormalizedRelationData
    (residualFunctional B p u) h2 D hnoCommon
  obtain ⟨C⟩ := exists_flat44CommonFactorCoordinateData hu hfocp h2 D
  refine ⟨ell, hflat, ⟨?_⟩⟩
  exact flatSyzygyInterpolationData_of_linearSyzygyResidues hu ell hflat
    (hasNonisotropicFlatLinearSyzygyResidues_of_generators hu ell hflat
      (hasSharpFlatLinearSyzygyGeneratorResidueBounds_of_commonFactor44
        hu hfocp huLI hgcdFree D R C ell hflat hreal hnonreal))

/-- Rank-four flat interpolation, given the two residue bounds. -/
theorem gcdFreeRankFlatInterpolation_four_of_residueBounds
    (hreal : CommonFactor44RealResidueBound)
    (hnonreal : CommonFactor44NonrealResidueBound) :
    HasGcdFreeRankFlatInterpolationTheorem 4 :=
  gcdFreeRankFlatInterpolation_four_of_commonFactor44
    (commonFactor44FlatInterpolation_of_residueBounds hreal hnonreal)

/-- Rank-four resolution, given the two residue bounds. -/
theorem gcdFreeRankResolution_four_of_residueBounds
    (hreal : CommonFactor44RealResidueBound)
    (hnonreal : CommonFactor44NonrealResidueBound) :
    HasGcdFreeRankResolutionTheorem 4 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_four_of_residueBounds hreal hnonreal)

/-- The real-residue bound holds for every syzygy datum. -/
theorem commonFactor44RealResidueBound : CommonFactor44RealResidueBound :=
  fun D _ _ _ rho₁ hker ↦
    D.evaluatedLinearSyzygySpan_ne_bot_of_kernel_two rho₁ hker

/-- The common-factor `(2,2,3)` branch supplies full flat interpolation
data, given the nonreal residue bound. -/
theorem commonFactor44FlatInterpolation_of_nonrealBound
    (hnonreal : CommonFactor44NonrealResidueBound) :
    HasCommonFactor44FlatInterpolation :=
  commonFactor44FlatInterpolation_of_residueBounds
    commonFactor44RealResidueBound hnonreal

/-- Rank-four resolution, given the nonreal residue bound. -/
theorem gcdFreeRankResolution_four_of_nonrealBound
    (hnonreal : CommonFactor44NonrealResidueBound) :
    HasGcdFreeRankResolutionTheorem 4 :=
  gcdFreeRankResolution_four_of_residueBounds
    commonFactor44RealResidueBound hnonreal

end Endpoint

/-- The nonreal residue bound, from the complexified syzygy count and the
hard lemma. -/
theorem commonFactor44NonrealResidueBound : CommonFactor44NonrealResidueBound :=
  fun D _ _ _ _ hK rho₁ rho₂ hmul hrho₁ hgKer ↦
    D.three_le_finrank_evaluatedLinearSyzygySpan_of_nonreal
      hK rho₁ rho₂ hmul hrho₁ hgKer

/-- The common-factor `(2,2,3)` branch is closed. -/
theorem commonFactor44FlatInterpolation : HasCommonFactor44FlatInterpolation :=
  commonFactor44FlatInterpolation_of_nonrealBound commonFactor44NonrealResidueBound

/-- The rank-four gcd-free interpolation theorem. -/
theorem gcdFreeRankFlatInterpolation_four :
    HasGcdFreeRankFlatInterpolationTheorem 4 :=
  gcdFreeRankFlatInterpolation_four_of_commonFactor44 commonFactor44FlatInterpolation

/-- The rank-four gcd-free resolution theorem. -/
theorem gcdFreeRankResolution_four : HasGcdFreeRankResolutionTheorem 4 :=
  gcdFreeRankResolution_four_of_nonrealBound commonFactor44NonrealResidueBound

end TernarySextic
