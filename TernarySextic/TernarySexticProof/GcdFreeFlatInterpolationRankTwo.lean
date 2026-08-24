import TernarySextic.TernarySexticProof.BinaryFlatCubicKernelDecomposition
import TernarySextic.TernarySexticProof.BinaryFlatCIRangeFiber
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedGlobalChart
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedBezout
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases
import TernarySextic.TernarySexticProof.GcdFreeFlatLefschetzRankCases
import TernarySextic.TernarySexticProof.HessianNullUniversalResidues
import TernarySextic.TernarySexticProof.FlatUniversalFiniteSpan
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyDimension
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyCodimension
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductCodimensionFive
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowReduction
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowElevenBudget
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductLinearFactorBudget
import TernarySextic.TernarySexticProof.BinaryFlat22ConormalCodimension
import TernarySextic.TernarySexticProof.BinaryFlat22ColonGrowthBudget
import TernarySextic.TernarySexticProof.BinaryFlat22GraphPresentationShadow
import TernarySextic.TernarySexticProof.FiveCubicLinearSyzygyPersistence
import TernarySextic.TernarySexticProof.FiveCubicQuadraticSyzygyDefect
import TernarySextic.TernarySexticProof.FiveCubicQuadraticSocleBound
import TernarySextic.TernarySexticProof.FiveCubicQuadraticSyzygySocleBridge
import TernarySextic.TernarySexticProof.FiveCubicQuotientKoszulStrand
import TernarySextic.TernarySexticProof.FiveCubicSocleNormalFormPersistence
import TernarySextic.TernarySexticProof.TaggedProjectiveCoordinatePermutations
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticRangeLoss
import TernarySextic.TernarySexticProof.BinaryFlat22SplitVisibleProduct
import TernarySextic.TernarySexticProof.BinaryFlat22SplitCINormalization
import TernarySextic.TernarySexticProof.BinaryFlat22PrincipalKernelRealization
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveAssembly

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- Faithful rank-two form of the remaining geometric lifting statement.
At every maximal residue of the flat apolar algebra, the honest universal
cubic-syzygy module has a nonzero fiber.  Hessian strictness upgrades this
nonvanishing to the nonisotropy needed for interpolation. -/
def HasGcdFreeRankTwoNonzeroUniversalResidues : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat

/-- Fixed-size form of the rank-two regularity input.  Since the flat
operator algebra has real dimension two, universality of a local coefficient
vector only has to be checked after multiplying by the two elements of a
fixed basis. -/
def HasGcdFreeRankTwoFinBasisLocalLifts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
          maximalResidueVector m c ≠ 0 ∧
            ∀ j : Fin 2,
              (fun i ↦
                flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * c i) ∈
                flatCubicSyzygyClassSpace hflat u hu

/-- Lower-degree rank-two endpoint.  Exact quadratic syzygies are already
universal in flat `(2,2)`, so six independent flat quadratic classes suffice
to make every maximal residue nonzero. -/
def HasGcdFreeRankTwoSixQuadraticSyzygyClasses : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      6 ≤ Module.finrank ℝ (flatQuadraticSyzygyClassSpace hflat u hu)

/-- Concrete product-space form of the lower-degree rank-two endpoint. -/
def HasGcdFreeRankTwoQuadraticProductFifteen : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      15 ≤ Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat)))

/-- Sharp relative form of the quadratic-product endpoint.  Only the
codimension of the invisible product inside the full factor product matters;
an absolute fifteen-dimensional lower bound is unnecessary. -/
def HasGcdFreeRankTwoQuadraticProductCodimensionFour : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 4

/-- The global numerical part of the exceptional rank-two endpoint, isolated
from the now-unconditional split-real chart construction.  It says that the
flat-zero quadratic coefficient products have codimension at most five in
the full quadratic factor product. -/
def HasGcdFreeRankTwoQuadraticProductCodimensionFive : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5

/-- The genuinely remaining low-shadow part of the rank-two product
estimate.  The complementary branch `12 ≤ dim (L S₁)` is unconditional,
so this predicate is restricted to the two possible values ten and eleven.

For `dim (L S₁) = 10`, there are now two exact formal endpoints.  The
ordinary route is `HasGcdFreeFiveCubicShadowTenPersistence`, reduced in
`FiveCubicLinearSyzygyPersistence` to the sharp five-by-five linear-syzygy
prolongation bound.  The honest flat-`(2,2)` graph route uses the full
preimage in `S₂ ⊕ S₁`; `BinaryFlat22GraphPresentationShadow` proves that it
is a six-plane and identifies the required growth exactly with presentation
shadow `13 → ≤ 22`. -/
def HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (⊤ : Submodule ℝ (Form 1))) < 12 →
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (LinearMap.ker (flatRhoTwo hflat))) + 5

/-- The only low-shadow case left after the unconditional degree-five
Koszul persistence theorem: the linear shadow has dimension exactly eleven. -/
def HasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (⊤ : Submodule ℝ (Form 1))) = 11 →
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (LinearMap.ker (flatRhoTwo hflat))) + 5

/-- The quotient-coordinate Koszul complex closes the actual flat rank-two
branch whenever the five factor cubics have ten-dimensional linear shadow. -/
theorem quadraticProduct_codim_le_five_of_rankTwo_shadow_ten
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (_hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hshadow : Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) = 10) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (LinearMap.ker (flatRhoTwo hflat))) + 5 := by
  let lambda := residualFunctional B p u
  let L := rankFiveFactorCubicSpan u hu
  let K₂ := LinearMap.ker (flatRhoTwo hflat)
  let D := submoduleProduct L K₂
  have h3 : apolarHilbertValue lambda 3 3 = 2 :=
    apolarHilbertValue_three_eq_two_of_flat22 hflat h2
  obtain ⟨e, q, he, hq, hK1, hQ2, _hdecomp⟩ :=
    exists_binaryFlat22_completeIntersection_decomposition
      lambda h1 h2 h3
  have hL : Module.finrank ℝ L = 5 := by
    exact finrank_rankFiveFactorCubicSpan_eq_five hu hli
  have hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L := by
    intro hcommon
    exact hgcdFree
      (factorCubicsHaveCommonLinearFactor_of_factorCubicSpan hu hcommon)
  have heq : IsRelPrime (homogenizeForm e) (homogenizeForm q) :=
    homogenized_e_q_isRelPrime_flat22
      lambda h1 e q he hq hK1 hQ2
  have heK1 : e ∈ leftApolarKernel lambda 1 5 := by
    rw [hK1]
    exact Submodule.mem_span_singleton_self e
  have heK₂ : ∀ s : Form 1, formMul e s ∈ K₂ := by
    intro s
    apply (flatRhoTwo_eq_zero_iff hflat _).2
    exact formMul_mem_leftApolarKernel e s heK1
  have hqK₂ : q ∈ K₂ := by
    apply (flatRhoTwo_eq_zero_iff hflat _).2
    have hqBinary : q ∈ binaryQuadraticApolarKernel lambda := by
      rw [hQ2]
      exact Submodule.mem_span_singleton_self q
    exact hqBinary.2
  have hEle : fixedLinearShadowBlock L e ≤ D := by
    rintro _ ⟨s, rfl⟩
    refine Submodule.span_induction
      (p := fun (f : Form 4) _hf ↦ formMul e f ∈ D)
      ?_ ?_ ?_ ?_ s.2
    · rintro _ ⟨ls, rfl⟩
      have hmem := formMul_mem_submoduleProduct ls.1.2
        (heK₂ (ls.2 : Form 1))
      have hassoc :
          formMul e (formMul (ls.1 : Form 3) (ls.2 : Form 1)) =
            formMul (ls.1 : Form 3) (formMul e (ls.2 : Form 1)) := by
        apply Subtype.ext
        simp only [formMul]
        ring
      rwa [hassoc]
    · simp
    · intro f g _hf _hg hfmem hgmem
      rw [formMul_add_right]
      exact D.add_mem hfmem hgmem
    · intro c f _hf hfmem
      rw [formMul_smul_right]
      exact D.smul_mem c hfmem
  have hQle : fixedQuadraticFactorBlock L q ≤ D := by
    rintro _ ⟨f, rfl⟩
    exact formMul_mem_submoduleProduct f.2 hqK₂
  have hfixedLe :
      fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q ≤ D :=
    sup_le hEle hQle
  have hfixedBudget := coupled_budget_of_shadow_ten
    hasGcdFreeFiveCubicShadowTenPersistence
    L e q he hq hL heq hnoCommon hshadow
  have hfixedDim : Module.finrank ℝ
      ↑(fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q) ≤
      Module.finrank ℝ D :=
    Submodule.finrank_mono hfixedLe
  have hfull : LinearMap.range
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [L, rankFiveFactorCubicSpan]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  rw [hfull]
  change Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
    Module.finrank ℝ D + 5
  omega

/-- In shadow eleven, weak `18`-dimensional persistence closes overlap at
most three; maximal overlap invokes the normalized `4,8` section and its
sharp `17`-dimensional consequence.  The CI generators are coprime, and
their fixed product blocks lie in the honest quadratic-kernel product. -/
theorem quadraticProduct_codim_le_five_of_rankTwo_shadow_eleven
    (hweak : HasGcdFreeFiveCubicShadowElevenWeakPersistence)
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hshadow : Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) = 11) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (LinearMap.ker (flatRhoTwo hflat))) + 5 := by
  let lambda := residualFunctional B p u
  let L := rankFiveFactorCubicSpan u hu
  let K₂ := LinearMap.ker (flatRhoTwo hflat)
  let D := submoduleProduct L K₂
  have h3 : apolarHilbertValue lambda 3 3 = 2 :=
    apolarHilbertValue_three_eq_two_of_flat22 hflat h2
  obtain ⟨e, q, a, b, he, hq, hK1, hQ2, hdecomp⟩ :=
    exists_binaryFlat22_factorCofactors hu hfocp h1 h2 h3
  have hL : Module.finrank ℝ L = 5 :=
    finrank_rankFiveFactorCubicSpan_eq_five hu hli
  have hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L := by
    intro hcommon
    exact hgcdFree
      (factorCubicsHaveCommonLinearFactor_of_factorCubicSpan hu hcommon)
  have heq : IsRelPrime (homogenizeForm e) (homogenizeForm q) :=
    homogenized_e_q_isRelPrime_flat22
      lambda h1 e q he hq hK1 hQ2
  have hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q) := by
    dsimp only [L, rankFiveFactorCubicSpan]
    exact span_cofactorFamily_le_flat22PresentationRange
      (admissiblePointCubics u hu) e q a (fun i ↦ (b i : Form 1)) hdecomp
  have heK1 : e ∈ leftApolarKernel lambda 1 5 := by
    rw [hK1]
    exact Submodule.mem_span_singleton_self e
  have heK₂ : ∀ s : Form 1, formMul e s ∈ K₂ := by
    intro s
    apply (flatRhoTwo_eq_zero_iff hflat _).2
    exact formMul_mem_leftApolarKernel e s heK1
  have hqK₂ : q ∈ K₂ := by
    apply (flatRhoTwo_eq_zero_iff hflat _).2
    have hqBinary : q ∈ binaryQuadraticApolarKernel lambda := by
      rw [hQ2]
      exact Submodule.mem_span_singleton_self q
    exact hqBinary.2
  have hEle : fixedLinearShadowBlock L e ≤ D := by
    rintro _ ⟨s, rfl⟩
    refine Submodule.span_induction
      (p := fun (f : Form 4) _hf ↦ formMul e f ∈ D)
      ?_ ?_ ?_ ?_ s.2
    · rintro _ ⟨ls, rfl⟩
      have hmem := formMul_mem_submoduleProduct ls.1.2
        (heK₂ (ls.2 : Form 1))
      have hassoc :
          formMul e (formMul (ls.1 : Form 3) (ls.2 : Form 1)) =
            formMul (ls.1 : Form 3) (formMul e (ls.2 : Form 1)) := by
        apply Subtype.ext
        simp only [formMul]
        ring
      rwa [hassoc]
    · simp
    · intro f g _hf _hg hfmem hgmem
      rw [formMul_add_right]
      exact D.add_mem hfmem hgmem
    · intro c f _hf hfmem
      rw [formMul_smul_right]
      exact D.smul_mem c hfmem
  have hQle : fixedQuadraticFactorBlock L q ≤ D := by
    rintro _ ⟨f, rfl⟩
    exact formMul_mem_submoduleProduct f.2 hqK₂
  have hfixedLe :
      fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q ≤ D :=
    sup_le hEle hQle
  have hfixedBudget :=
    coupled_budget_of_shadow_eleven_of_weakPersistence_of_maximalOverlapPersistence
      hweak hmaximal
      L e q he hq hL heq hrange hnoCommon hshadow
  have hfixedDim : Module.finrank ℝ
      ↑(fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q) ≤
      Module.finrank ℝ D :=
    Submodule.finrank_mono hfixedLe
  have hfull : LinearMap.range
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [L, rankFiveFactorCubicSpan]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  rw [hfull]
  change Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
    Module.finrank ℝ D + 5
  omega

/-- Weak generic persistence together with the direct normalized
maximal-overlap endpoint discharges the exact rank-two shadow-eleven
predicate. -/
theorem hasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive_of_weakPersistence_of_maximalOverlapPersistence
    (hweak : HasGcdFreeFiveCubicShadowElevenWeakPersistence)
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence) :
    HasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive := by
  intro B p u hu hfocp hli hgcdFree _hrank ell hflat h1 h2 hshadow
  exact quadraticProduct_codim_le_five_of_rankTwo_shadow_eleven
    hweak hmaximal
    hu hfocp hli hgcdFree ell hflat h1 h2 hshadow

/-- Consequently the low-shadow rank-two predicate is reduced, without an
extra persistence hypothesis, to its exact eleven-dimensional branch. -/
theorem hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_shadowEleven
    (h11 : HasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive) :
    HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive := by
  intro B p u hu hfocp hli hgcdFree _hrank ell hflat h1 h2 hsmall
  rcases rankFiveFactorCubicLinearShadow_eq_ten_or_eleven_or_twelve_le
      hu hli hgcdFree with h10 | h11dim | hlarge
  · exact quadraticProduct_codim_le_five_of_rankTwo_shadow_ten
      hu hfocp hli hgcdFree ell hflat h1 h2 h10
  · exact h11 B p u hu hfocp hli hgcdFree _hrank ell hflat h1 h2 h11dim
  · omega

/-- With the unconditional ten-shadow branch already supplied by the
quotient Koszul complex, the two honest shadow-eleven persistence endpoints
close the complete low-shadow rank-two predicate. -/
theorem hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_weakPersistence_of_maximalOverlapPersistence
    (hweak : HasGcdFreeFiveCubicShadowElevenWeakPersistence)
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence) :
    HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive :=
  hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_shadowEleven
    (hasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive_of_weakPersistence_of_maximalOverlapPersistence
      hweak hmaximal)

/-- The socle normal form makes weak shadow-eleven persistence
unconditional, leaving only the sharp maximal-overlap endpoint. -/
theorem hasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive_of_maximalOverlapPersistence
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence) :
    HasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive :=
  hasGcdFreeRankTwoShadowElevenQuadraticProductCodimensionFive_of_weakPersistence_of_maximalOverlapPersistence
    hasGcdFreeFiveCubicShadowElevenWeakPersistence hmaximal

/-- Both the ten-shadow branch and the generic part of shadow eleven are
unconditional; maximal fixed-block overlap is the sole remaining low-shadow
rank-two input. -/
theorem hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_maximalOverlapPersistence
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence) :
    HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive :=
  hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_weakPersistence_of_maximalOverlapPersistence
    hasGcdFreeFiveCubicShadowElevenWeakPersistence hmaximal

/-- The two shadow-eleven persistence calculations are unconditional, so
the complete low-shadow quadratic-product estimate is unconditional. -/
theorem hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive :
    HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive :=
  hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_maximalOverlapPersistence
    hasFlat22ShadowElevenMaximalOverlapPersistence

/-- Factor-dependent regularity remainder after passing to the conormal
module of the flat binary `(1,2)` complete intersection.  The full global
codimension-five problem reduces to this one-dimensional degree-five
saturation defect once the fixed CI conormal count is supplied. -/
def HasGcdFreeRankTwoQuadraticKernelProductSaturationDefectOne : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      HasFlat22QuadraticKernelProductSaturationDefectOne hflat u hu

/-- Sharp regularity form of the remaining global rank-two inequality.  It
keeps the exact tradeoff between the image in the fixed conormal quotient
`K₅ / K₂K₃` and the saturation kernel `(LS₂ ∩ K₂K₃) / LK₂`. -/
def HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive :
    Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      HasFlat22QuadraticKernelProductConormalSaturationBudgetFive
        hflat u hu

/-- Pointwise refinement of the rank-two quadratic endpoint.  At each
maximal component, imposing coefficient vanishing may lose at most four
degree-five product directions. -/
def HasGcdFreeRankTwoQuadraticRangeLossFour : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      HasBinaryFlat22QuadraticRangeLossFour hflat u hu

/-- Exact exceptional-branch boundary: the global quadratic product has
codimension at most five, and at each maximal component coefficients
vanishing there contribute one direction beyond the globally flat-zero
coefficient product. -/
def HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      HasBinaryFlat22QuadraticLocalGainOne hflat u hu

/-- Sharp version of the codimension-five boundary: only real maximal
components require a new local product direction; nonreal components are
automatic. -/
def HasGcdFreeRankTwoQuadraticCodimFiveRealLocalGainOne : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      HasBinaryFlat22QuadraticRealLocalGainOne hflat u hu

/-- SOCP-sharp codimension-five boundary: local gain is required only at
the real non-square-zero components.  Nonreal components are automatic and
the dual-number component is eliminated by Hessian strictness. -/
def HasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      HasBinaryFlat22QuadraticReducedRealLocalGainOne hflat u hu

/-- Coordinate form of the last split-real rank-two obligation.  It pairs
the unconditional codimension-five estimate with normalized binary split
charts in which invisibility forces `span(b)*y ⊆ span(b)*x`.  The latter
condition is converted to local gain by the Koszul calculation in
`BinaryFlat22SplitVisibleProduct`. -/
def HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      HasBinaryFlat22SplitCofactorStabilityCharts hflat u hu

/-- Geometric normalization form of the remaining split-real input.  The
polynomial cancellation and cofactor-stability conclusion are now proved;
this predicate asks only for the standard split complete-intersection chart
at each reduced real component. -/
def HasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      HasBinaryFlat22NormalizedSplitCICharts hflat u hu

/-- Blueprint cofactor form of the sole remaining split rank-two input.
The global codimension-five estimate handles nonreal and dual components;
on a genuine binary `(2,2)` factor presentation, only complementary-
idempotent cofactor-kernel vectors must have honest cubic lifts. -/
def HasGcdFreeRankTwoQuadraticCodimFiveComplementKernelRealization : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2),
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 ∧
      ∀ (e : Form 1) (q : Form 2)
        (a : Fin 5 → Form 2) (b : Fin 5 → Form 1),
        e ≠ 0 → q ≠ 0 →
        (∀ i : Fin 5, admissiblePointCubics u hu i =
          formMul e (a i) + formMul q (b i)) →
        Flat22ReducedComplementKernelIsHonestlyRealized
          hu ell hflat a b

/-- Two honest basis-multiplier lifts at every maximal residue imply the
faithful universal-residue boundary for residual rank two. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_finBasisLocalLifts
    (hlift : HasGcdFreeRankTwoFinBasisLocalLifts) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_finBasis_mul_classes
      hu ell hflat h2
        (hlift B p u hu hfocp hli hgcdFree hrank ell hflat h2)

/-- The six-dimensional quadratic-syzygy estimate implies the faithful
rank-two universal-residue boundary. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_sixQuadraticClasses
    (hquad : HasGcdFreeRankTwoSixQuadraticSyzygyClasses) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  exact hasNonzeroUniversalFlatCubicSyzygyResidues_of_six_quadraticClasses
    hu ell hflat h1 h2
      (hquad B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

theorem hasGcdFreeRankTwoSixQuadraticSyzygyClasses_of_productFifteen
    (hproduct : HasGcdFreeRankTwoQuadraticProductFifteen) :
    HasGcdFreeRankTwoSixQuadraticSyzygyClasses := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact
    six_le_finrank_flatQuadraticSyzygyClassSpace_of_product_ge_fifteen
      hu hfocp ell hflat h1 h2
        (hproduct B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

/-- The sharp codimension-four product estimate implies the faithful
rank-two universal-residue boundary. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticProductCodimensionFour
    (hproduct : HasGcdFreeRankTwoQuadraticProductCodimensionFour) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticProductCodim
      hu ell hflat h1 h2
        (hproduct B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

/-- The pointwise range-loss-four estimate implies the faithful rank-two
universal-residue boundary. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticRangeLossFour
    (hloss : HasGcdFreeRankTwoQuadraticRangeLossFour) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat22_quadraticRangeLossFour
      hu ell hflat h1 h2
        (hloss B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

/-- Global codimension five plus one local product direction closes the
exceptional rank-two branch. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticCodimFiveLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨hglobal, hgain⟩ :=
    hproduct B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  have hloss : HasBinaryFlat22QuadraticRangeLossFour hflat u hu :=
    hasBinaryFlat22QuadraticRangeLossFour_of_globalCodimFive_of_localGainOne
      hflat u hu hglobal hgain
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat22_quadraticRangeLossFour
      hu ell hflat h1 h2 hloss

/-- The sharp real-component-only local gain condition closes rank two. -/
theorem hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticCodimFiveRealLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveRealLocalGainOne) :
    HasGcdFreeRankTwoNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨hglobal, hgain⟩ :=
    hproduct B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_globalCodimFive_of_realLocalGainOne
      hu ell hflat h1 h2 hglobal hgain

/-- The split cofactor-stability charts discharge the reduced-real local
gain field of the SOCP-sharp codimension-five endpoint. -/
theorem hasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne_of_splitCharts
    (hcharts :
      HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts) :
    HasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  obtain ⟨hglobal, hsplit⟩ :=
    hcharts B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact ⟨hglobal,
    hasBinaryFlat22QuadraticReducedRealLocalGainOne_of_splitCharts
      hflat u hu hgcdFree hsplit⟩

/-- Normalized split complete-intersection charts imply the already packaged
cofactor-stability boundary by the field-free kernel decomposition and the
proved polynomial cancellation. -/
theorem hasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts_of_normalizedSplitCI
    (hcharts :
      HasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts) :
    HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  obtain ⟨hglobal, hnormalized⟩ :=
    hcharts B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact ⟨hglobal,
    hasBinaryFlat22SplitCofactorStabilityCharts_of_normalizedSplitCI
      hflat u hu hnormalized⟩

/-- The split-real geometry in the codimension-five endpoint is automatic
for an actual flat `(2,2)` residual algebra.  Thus the bundled normalized
chart predicate is equivalent, for rank-two resolution purposes, to its
remaining global numerical product estimate. -/
theorem hasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts_of_productCodimensionFive
    (hproduct : HasGcdFreeRankTwoQuadraticProductCodimensionFive) :
    HasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact ⟨hproduct B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2,
    hasBinaryFlat22NormalizedSplitCICharts_of_flat22
      hu hfocp ell hflat h1 h2⟩

/-- The high-shadow part of the product estimate is now unconditional, so
proving only the cases `dim (L S₁) < 12` supplies the original global
rank-two predicate.  The sharp shadow lower bound shows these are exactly
dimensions ten and eleven. -/
theorem hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_lowShadow
    (hlow : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive) :
    HasGcdFreeRankTwoQuadraticProductCodimensionFive := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  by_cases hshadow : 12 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1)))
  · simpa [rankFiveFactorCubicSpan] using
      quadraticProduct_codim_le_five_of_twelve_le_linearShadow
        hu hfocp ell hflat h1 h2 hshadow
  · have hsmall : Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (⊤ : Submodule ℝ (Form 1))) < 12 := by
      omega
    simpa [rankFiveFactorCubicSpan] using
      hlow B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2 hsmall

/-- The blueprint regularity route to the remaining global rank-two bound:
the fixed binary-CI conormal count leaves only a one-dimensional saturation
defect for the factor ideal. -/
theorem hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_kernelProductSaturation
    (hconormal :
      HasFlat22QuadraticCubicKernelProductConormalFourTheorem)
    (hsaturation :
      HasGcdFreeRankTwoQuadraticKernelProductSaturationDefectOne) :
    HasGcdFreeRankTwoQuadraticProductCodimensionFive := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact quadraticProduct_codim_le_five_of_kernelProduct_conditions
    hu hfocp ell hflat
    (hconormal (residualFunctional B p u) ell hflat h1 h2)
    (hsaturation B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

/-- The fixed binary complete-intersection conormal count is unconditional. -/
theorem hasFlat22QuadraticCubicKernelProductConormalFour :
    HasFlat22QuadraticCubicKernelProductConormalFourTheorem := by
  intro lambda ell hflat h1 h2
  exact flat22_quadraticCubicKernelProduct_conormal_codim_le_four
    hflat h1 h2

/-- With the fixed conormal count discharged, the separate `4 + 1`
sufficient route retains only its explicit saturation-defect assumption. -/
theorem hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_saturationDefectOne
    (hsaturation :
      HasGcdFreeRankTwoQuadraticKernelProductSaturationDefectOne) :
    HasGcdFreeRankTwoQuadraticProductCodimensionFive :=
  hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_kernelProductSaturation
    hasFlat22QuadraticCubicKernelProductConormalFour hsaturation

/-- The coupled conormal/saturation budget is an exact, not merely
sufficient, reformulation of the global product codimension-five endpoint. -/
theorem hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_kernelProductBudget
    (hbudget :
      HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive) :
    HasGcdFreeRankTwoQuadraticProductCodimensionFive := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2
  exact (quadraticKernelProduct_budgetFive_iff_productCodimFive
    hu hfocp ell hflat).1
      (hbudget B p u hu hfocp hli hgcdFree hrank ell hflat h1 h2)

/-- Nonzero honest universal fibers close rank-two interpolation: SOCP
strictness supplies nonisotropy, after which selector gluing constructs a
unit coordinate sum-of-squares weight. -/
theorem gcdFreeRankFlatInterpolation_two_of_nonzeroUniversalResidues
    (hresidue : HasGcdFreeRankTwoNonzeroUniversalResidues) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  have hnonzero :=
    hresidue B p u hu hsocp.1 hli hgcdFree hrank ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hresidue : HasGcdFreeRankTwoNonzeroUniversalResidues) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_nonzeroUniversalResidues hresidue)

theorem gcdFreeRankResolution_two_of_finBasisLocalLifts
    (hlift : HasGcdFreeRankTwoFinBasisLocalLifts) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_finBasisLocalLifts hlift)

theorem gcdFreeRankResolution_two_of_sixQuadraticClasses
    (hquad : HasGcdFreeRankTwoSixQuadraticSyzygyClasses) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_sixQuadraticClasses hquad)

theorem gcdFreeRankResolution_two_of_quadraticProductFifteen
    (hproduct : HasGcdFreeRankTwoQuadraticProductFifteen) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_sixQuadraticClasses
    (hasGcdFreeRankTwoSixQuadraticSyzygyClasses_of_productFifteen hproduct)

theorem gcdFreeRankResolution_two_of_quadraticProductCodimensionFour
    (hproduct : HasGcdFreeRankTwoQuadraticProductCodimensionFour) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticProductCodimensionFour
      hproduct)

theorem gcdFreeRankResolution_two_of_quadraticRangeLossFour
    (hloss : HasGcdFreeRankTwoQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticRangeLossFour hloss)

theorem gcdFreeRankResolution_two_of_quadraticCodimFiveLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticCodimFiveLocalGainOne
      hproduct)

theorem gcdFreeRankResolution_two_of_quadraticCodimFiveRealLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveRealLocalGainOne) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_nonzeroUniversalResidues
    (hasGcdFreeRankTwoNonzeroUniversalResidues_of_quadraticCodimFiveRealLocalGainOne
      hproduct)

/-- The SOCP-sharp branchwise endpoint: only split reduced real components
need the remaining visible-product input. -/
theorem gcdFreeRankFlatInterpolation_two_of_quadraticCodimFiveReducedRealLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨hglobal, hgain⟩ :=
    hproduct B p u hu hsocp.1 hli hgcdFree hrank ell hflat h1 h2
  have hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues
      hu ell hflat :=
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_globalCodimFive_of_reducedRealLocalGainOne
      hsymm hu hsocp ell hflat h1 h2 hglobal hgain
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_two_of_quadraticCodimFiveReducedRealLocalGainOne
    (hproduct : HasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_quadraticCodimFiveReducedRealLocalGainOne
      hproduct)

/-- Public rank-two resolution endpoint for the normalized split-coordinate
calculation. -/
theorem gcdFreeRankResolution_two_of_quadraticCodimFiveSplitCofactorStabilityCharts
    (hcharts :
      HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticCodimFiveReducedRealLocalGainOne
    (hasGcdFreeRankTwoQuadraticCodimFiveReducedRealLocalGainOne_of_splitCharts
      hcharts)

/-- Sharp rank-two endpoint after the split polynomial calculation: only
existence of the normalized reduced-real split CI charts remains. -/
theorem gcdFreeRankResolution_two_of_quadraticCodimFiveNormalizedSplitCICharts
    (hcharts :
      HasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticCodimFiveSplitCofactorStabilityCharts
    (hasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts_of_normalizedSplitCI
      hcharts)

/-- Rank two is resolved once the sole remaining global codimension-five
product estimate is supplied; the reduced-real split charts and their local
visible-product gain are unconditional consequences of flat `(2,2)`. -/
theorem gcdFreeRankResolution_two_of_quadraticProductCodimensionFive
    (hproduct : HasGcdFreeRankTwoQuadraticProductCodimensionFive) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticCodimFiveNormalizedSplitCICharts
    (hasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts_of_productCodimensionFive
      hproduct)

/-- Sharp low-shadow resolution boundary.  The dimension-at-least-twelve
branch has been discharged, leaving only shadows ten and eleven. -/
theorem gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive
    (hlow : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticProductCodimensionFive
    (hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_lowShadow hlow)

/-- With weak shadow-eleven persistence now unconditional, rank two is
reduced exactly to the sharp maximal-overlap persistence statement. -/
theorem gcdFreeRankResolution_two_of_maximalOverlapPersistence
    (hmaximal : HasFlat22ShadowElevenMaximalOverlapPersistence) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive
    (hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive_of_maximalOverlapPersistence
      hmaximal)

/-- The gcd-free residual rank-two branch is unconditional. -/
theorem gcdFreeRankResolution_two :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_maximalOverlapPersistence
    hasFlat22ShadowElevenMaximalOverlapPersistence

/-- Regularity/conormal form of the remaining rank-two endpoint. -/
theorem gcdFreeRankResolution_two_of_kernelProductSaturationDefectOne
    (hconormal :
      HasFlat22QuadraticCubicKernelProductConormalFourTheorem)
    (hsaturation :
      HasGcdFreeRankTwoQuadraticKernelProductSaturationDefectOne) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticProductCodimensionFive
    (hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_kernelProductSaturation
      hconormal hsaturation)

/-- The fixed conormal factor is now proved, so the separate sufficient
route can be invoked from the saturation-defect-one condition alone. -/
theorem gcdFreeRankResolution_two_of_saturationDefectOne
    (hsaturation :
      HasGcdFreeRankTwoQuadraticKernelProductSaturationDefectOne) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticProductCodimensionFive
    (hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_saturationDefectOne
      hsaturation)

/-- Sharp conormal/saturation-budget form of rank-two resolution. -/
theorem gcdFreeRankResolution_two_of_kernelProductConormalSaturationBudgetFive
    (hbudget :
      HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_two_of_quadraticProductCodimensionFive
    (hasGcdFreeRankTwoQuadraticProductCodimensionFive_of_kernelProductBudget
      hbudget)

/-- The same sharp branch decomposition expressed through the binary
complete-intersection cofactor kernel. -/
theorem gcdFreeRankFlatInterpolation_two_of_quadraticCodimFiveComplementKernel
    (hproduct :
      HasGcdFreeRankTwoQuadraticCodimFiveComplementKernelRealization) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨hglobal, hrealize⟩ :=
    hproduct B p u hu hsocp.1 hli hgcdFree hrank ell hflat h1 h2
  obtain ⟨e, q, a, b, he, hq, _hK1, _hK2, hdecomp⟩ :=
    exists_binaryFlat22_factorCofactors hu hsocp.1 h1 h2 h3
  let bForm : Fin 5 → Form 1 := fun i ↦ (b i : Form 1)
  have hdecomp' : ∀ i : Fin 5,
      admissiblePointCubics u hu i =
        formMul e (a i) + formMul q (bForm i) := by
    intro i
    simpa [admissiblePointCubics, bForm] using hdecomp i
  have hcomplement : Flat22ReducedComplementKernelIsHonestlyRealized
      hu ell hflat a bForm :=
    hrealize e q a bForm he hq hdecomp'
  have hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues
      hu ell hflat :=
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_globalCodimFive_of_flat22Complement
      hsymm hu hsocp ell hflat h1 h2 hglobal a bForm hcomplement
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_two_of_quadraticCodimFiveComplementKernel
    (hproduct :
      HasGcdFreeRankTwoQuadraticCodimFiveComplementKernelRealization) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_quadraticCodimFiveComplementKernel
      hproduct)

/-! # The residual rank-two interpolation endpoint

The numerical rank-two branch is already known to have binary flat Hilbert
pair `(2,2)`.  Its cubic apolar kernel is the complete intersection generated
by one linear form and one quadratic form.  The five factor cubics therefore
have presentations

`u_i = e * a_i + q * b_i`.

The weakest currently encoded local input is a three-dimensional range-fiber
candidate at every maximal residue.  A natural stronger input asks for the
entire kernel of the two cofactor rows to lift.  A further concrete sufficient
route is the saturated-minor
calculation developed in the `BinaryFlatSaturated*` modules: cancel a common
polynomial factor from the quadratic-linear cofactor minors and prove that
the divided minor classes generate the unit ideal of the two-dimensional
flat operator algebra.  This file records both boundaries and connects them
to the public rankwise interpolation interface. -/

/-- Weakest currently encoded rank-two range-fiber input: at each maximal
residue, some three-dimensional candidate space has honest universal lifts. -/
def HasGcdFreeRankTwoThreeDimensionalRangeFiberData : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasUniversalFlatCubicThreeDimensionalRangeFiberExactness hu hflat

/-- Full cofactor-kernel rank-two input: complete-intersection cofactors whose
two-row relations have honest universal range-fiber lifts at every maximal
residue. -/
def HasGcdFreeRankTwoCofactorRangeFiberData : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      ∃ e : Form 1, ∃ q : Form 2,
        ∃ a : Fin 5 → Form 2, ∃ b : Fin 5 → Form 1,
          (∀ i : Fin 5,
            admissiblePointCubics u hu i =
              formMul e (a i) + formMul q (b i)) ∧
          HasUniversalFlat22CofactorRangeFiberExactness
            hu hflat a b

/-- A stronger sufficient algebraic input in residual rank two.  For any adapted
flat Lefschetz form, the five factor cubics admit binary complete-intersection
cofactors whose saturated quadratic-linear minors are globally unimodular in
the flat operator algebra. -/
def HasGcdFreeRankTwoSaturatedCofactorData : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      ∃ e : Form 1, ∃ q : Form 2,
        ∃ a : Fin 5 → Form 2, ∃ b : Fin 5 → Form 1,
          (∀ i : Fin 5,
            admissiblePointCubics u hu i =
              formMul e (a i) + formMul q (b i)) ∧
          HasGloballyUnimodularSaturatedFlat22Minors
            (hflat := hflat) a b

/-- More concrete homogeneous form of the remaining input.  After common
factor cancellation, the divided quadratic minors admit a degree-three
Bézout identity for the cube of the chosen Lefschetz form. -/
def HasGcdFreeRankTwoSaturatedBezoutData : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (_hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      ∃ e : Form 1, ∃ q : Form 2,
        ∃ a : Fin 5 → Form 2, ∃ b : Fin 5 → Form 1,
          (∀ i : Fin 5,
            admissiblePointCubics u hu i =
              formMul e (a i) + formMul q (b i)) ∧
          HasSaturatedFlat22BezoutIdentity ell a b

/-- Cofactor-level version of the saturated calculation.  The
complete-intersection cofactors themselves are already constructed by
`exists_binaryFlat22_factorCofactors`; what remains is the saturated Bézout
identity for any such nonzero pair of generators.  This is the narrowest
input for the saturated route, not a claim that every rank-two family must
have a common minor factor. -/
def HasGcdFreeRankTwoSaturatedBezoutForCofactors : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 2 →
    ∀ (ell : Form 1)
      (_hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (q : Form 2)
      (a : Fin 5 → Form 2) (b : Fin 5 → Form 1),
      e ≠ 0 → q ≠ 0 →
      (∀ i : Fin 5,
        admissiblePointCubics u hu i =
          formMul e (a i) + formMul q (b i)) →
      HasSaturatedFlat22BezoutIdentity ell a b

/-- The existing complete-intersection decomposition reduces bundled
Bézout data to the cofactor-level calculation alone. -/
theorem hasGcdFreeRankTwoSaturatedBezoutData_of_forCofactors
    (hcofactor : HasGcdFreeRankTwoSaturatedBezoutForCofactors) :
    HasGcdFreeRankTwoSaturatedBezoutData := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hfocp hli hgcdFree
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨e, q, a, b, he, hq, _hK1, _hQ2, hdecomp⟩ :=
    exists_binaryFlat22_factorCofactors hu hfocp h1 h2 h3
  exact ⟨e, q, a, fun i ↦ (b i : Form 1), hdecomp,
    hcofactor B p u hu hfocp hli hgcdFree hrank ell hflat
      e q a (fun i ↦ (b i : Form 1)) he hq hdecomp⟩

/-- A homogeneous Bézout certificate implies the global saturated-minor
certificate used by the interpolation endpoint. -/
theorem hasGcdFreeRankTwoSaturatedCofactorData_of_bezout
    (hbezout : HasGcdFreeRankTwoSaturatedBezoutData) :
    HasGcdFreeRankTwoSaturatedCofactorData := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  obtain ⟨e, q, a, b, hdecomp, hidentity⟩ :=
    hbezout B p u hu hfocp hli hgcdFree hrank ell hflat
  exact ⟨e, q, a, b, hdecomp,
    hasGloballyUnimodularSaturatedFlat22Minors_of_bezout
      a b hidentity⟩

/-- A three-dimensional honest range-fiber candidate is enough for the
rank-two interpolation endpoint. -/
theorem gcdFreeRankFlatInterpolation_two_of_threeDimensionalRangeFiberData
    (hfiber : HasGcdFreeRankTwoThreeDimensionalRangeFiberData) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_threeDimensionalRangeFiber
      hu hflat
        (hfiber B p u hu hsocp.1 hli hgcdFree hrank ell hflat)⟩⟩

theorem gcdFreeRankResolution_two_of_threeDimensionalRangeFiberData
    (hfiber : HasGcdFreeRankTwoThreeDimensionalRangeFiberData) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_threeDimensionalRangeFiberData
      hfiber)

/-- Honest range-fiber exactness for the full cofactor kernel is a convenient
stronger local boundary. -/
theorem gcdFreeRankFlatInterpolation_two_of_cofactorRangeFiberData
    (hfiber : HasGcdFreeRankTwoCofactorRangeFiberData) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  obtain ⟨_e, _q, a, b, _hdecomp, hlocal⟩ :=
    hfiber B p u hu hsocp.1 hli hgcdFree hrank ell hflat
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_flat22CofactorRangeFiberExactness
      hu hflat a b hlocal⟩⟩

theorem gcdFreeRankResolution_two_of_cofactorRangeFiberData
    (hfiber : HasGcdFreeRankTwoCofactorRangeFiberData) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_cofactorRangeFiberData hfiber)

/-- Global saturated-minor data supplies the complete rank-two flat
interpolation package. -/
theorem gcdFreeRankFlatInterpolation_two_of_saturatedCofactorData
    (hsaturated : HasGcdFreeRankTwoSaturatedCofactorData) :
    HasGcdFreeRankFlatInterpolationTheorem 2 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :
      apolarHilbertValue (residualFunctional B p u) 2 4 ≤
        apolarHilbertValue (residualFunctional B p u) 3 3 :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  have h1 :
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · exact h1
    · have hlow :=
        three_le_apolarHilbertValue_two_four_of_one_five_eq_three
          (residualFunctional B p u) h1
      omega
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_two hrank hmono
  obtain ⟨e, q, a, b, hdecomp, hglobal⟩ :=
    hsaturated B p u hu hsocp.1 hli hgcdFree hrank ell hflat
  refine ⟨ell, hflat, ⟨?_⟩⟩
  exact flatSyzygyInterpolationData_of_globalSaturatedFlat22
    hu hflat h1 h2 e q a b hdecomp hglobal

/-- Consequently the same saturated-minor calculation closes the public
residual rank-two resolution branch. -/
theorem gcdFreeRankResolution_two_of_saturatedCofactorData
    (hsaturated : HasGcdFreeRankTwoSaturatedCofactorData) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_saturatedCofactorData hsaturated)

/-- The concrete saturated Bézout calculation closes rank two. -/
theorem gcdFreeRankFlatInterpolation_two_of_saturatedBezoutData
    (hbezout : HasGcdFreeRankTwoSaturatedBezoutData) :
    HasGcdFreeRankFlatInterpolationTheorem 2 :=
  gcdFreeRankFlatInterpolation_two_of_saturatedCofactorData
    (hasGcdFreeRankTwoSaturatedCofactorData_of_bezout hbezout)

theorem gcdFreeRankResolution_two_of_saturatedBezoutData
    (hbezout : HasGcdFreeRankTwoSaturatedBezoutData) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_saturatedBezoutData hbezout)

/-- Cofactor-level saturated Bézout is the narrowest implemented input for
this particular sufficient route. -/
theorem gcdFreeRankFlatInterpolation_two_of_saturatedBezoutForCofactors
    (hcofactor : HasGcdFreeRankTwoSaturatedBezoutForCofactors) :
    HasGcdFreeRankFlatInterpolationTheorem 2 :=
  gcdFreeRankFlatInterpolation_two_of_saturatedBezoutData
    (hasGcdFreeRankTwoSaturatedBezoutData_of_forCofactors hcofactor)

theorem gcdFreeRankResolution_two_of_saturatedBezoutForCofactors
    (hcofactor : HasGcdFreeRankTwoSaturatedBezoutForCofactors) :
    HasGcdFreeRankResolutionTheorem 2 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_two_of_saturatedBezoutForCofactors
      hcofactor)

end TernarySextic
