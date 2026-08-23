import TernarySextic.TernarySexticProof.BinaryFlatCubicKernelDecomposition
import TernarySextic.TernarySexticProof.BinaryFlat33LinearSyzygyResidues
import TernarySextic.TernarySexticProof.BinaryFlat33OneLocalizedCubicSyzygyLift
import TernarySextic.TernarySexticProof.BinaryFlat33PrincipalKernelRealization
import TernarySextic.TernarySexticProof.BinaryFlat33PrincipalMinorGeneration
import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuadraticBounds
import TernarySextic.TernarySexticProof.BinaryFlat33QuadraticCorrectionTor
import TernarySextic.TernarySexticProof.BinaryFlat33SaturatedMinorObstruction
import TernarySextic.TernarySexticProof.BinaryFlatLefschetz
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedGlobalChart
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticSyzygyDimension
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticProductRangeLoss
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedQuadraticRowCokernel
import TernarySextic.TernarySexticProof.EssentialFlat33OneQuadraticConormalObstruction
import TernarySextic.TernarySexticProof.EssentialFlat33OneLocalizedCubicSyzygyLift
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases
import TernarySextic.TernarySexticProof.GcdFreeHilbertRankCases
import TernarySextic.TernarySexticProof.HessianNullUniversalResidues
import TernarySextic.TernarySexticProof.FlatUniversalFiniteSpan
import TernarySextic.TernarySexticProof.SmallApolarGrowthMacaulay

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-- Faithful rank-three form of the remaining geometric lifting statement.
It covers both the binary and essential `(3,3)` branches: every maximal
residue of the honest universal cubic-syzygy module is merely required to be
nonzero.  SOCP strictness supplies nonisotropy afterwards. -/
def HasGcdFreeRankThreeNonzeroUniversalResidues : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat

/-- Fixed-size form of the rank-three regularity input.  The flat operator
algebra has real dimension three, so only three basis multipliers need to be
restored to honest exact cubic syzygies at each maximal residue. -/
def HasGcdFreeRankThreeFinBasisLocalLifts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3),
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
          maximalResidueVector m c ≠ 0 ∧
            ∀ j : Fin 3,
              (fun i ↦
                flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * c i) ∈
                flatCubicSyzygyClassSpace hflat u hu

/-- Linear-syzygy form of the remaining rank-three local statement.  At
each maximal ideal, at most two dimensions of the honest global linear
syzygies may have all five coefficients in that ideal. -/
def HasGcdFreeRankThreeLinearSyzygyResidueBound : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasAtMostTwoInvisibleFlatLinearSyzygies hflat u hu

/-- Quadratic range-loss form of the genuinely ternary rank-three input.
This is deliberately restricted to the essential `h₁ = 3` branch; the
binary `h₁ = 2` branch uses the honest principal cofactor-kernel route. -/
def HasGcdFreeRankThreeEssentialQuadraticRangeLossFour : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasEssentialFlat33QuadraticRangeLossFour hflat u hu

/-- Product-space version of the essential rank-three input.  It is kept
distinct from the map-theoretic range-loss predicate so that the remaining
fixed-degree Hilbert-function inequality is visible in theorem statements. -/
def HasGcdFreeRankThreeEssentialQuadraticProductCodimensionFour : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasEssentialFlat33QuadraticProductCodimensionFour hflat u hu

/-- Fixed-degree augmented Hilbert--Burch lifting input in the essential
branch.  Quantifying over presentations lets the canonical cofactor and
Hilbert--Burch rows be chosen internally by the conversion theorem. -/
def HasGcdFreeRankThreeEssentialQuadraticConormalLifts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      HasEssentialFlat33QuadraticConormalLifts (hflat := hflat) a s

/-- Weakened degree-two essential rank-three input: for each maximal
component, only one suitable nonzero local conormal relation must lift to an
honest quadratic augmented relation.  This is still stronger than the
degree-three syzygy lift supplied by blueprint regularity. -/
def HasGcdFreeRankThreeEssentialOneQuadraticConormalLift : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      HasEssentialFlat33OneQuadraticConormalLift (hflat := hflat) a s

/-- Blueprint-faithful degree-three essential input.  At each maximal
component one visible coefficient vector is chosen, and only its products by
the three canonical flat-algebra basis elements must lift to honest cubic
factor syzygies. -/
def HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3),
      HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2

/-- Blueprint-faithful degree-three binary input.  Unlike the stronger
pivot-quadratic correction condition, this asks only for the one visible
local cubic relation and its three flat-algebra basis multiples which the
regularity argument actually supplies. -/
def HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3),
      HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2

/-- Narrow coefficient-correction boundary which implies the conormal-lift
predicate.  Only genuine factor/Hilbert--Burch presentations are included. -/
def HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      HasEssentialFlat33AugmentedQuadraticRowCorrection
        (hflat := hflat) a s

/-- Numerical cokernel form of augmented row correction.  It says that,
for every genuine essential Hilbert--Burch presentation and every maximal
residue, the invisible quadratic image has the full dimension of the
intersection between the augmented row range and the invisible cubic rows. -/
def HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        Module.finrank ℝ
            ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
              (essentialFlat33AugmentedQuadraticRowMap a s)) =
          Module.finrank ℝ
            ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
              essentialFlat33InvisibleCubicRows m)

/-- Branch-specific nonzero-residue interface used to combine either new
essential endpoint with the existing saturated binary branch. -/
def HasGcdFreeRankThreeEssentialNonzeroUniversalResidues : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat

/-! # The residual rank-three branch

Rank three is numerically easier than the other middle ranks: the cubic
Hilbert value is three, and the unconditional cubic-shadow estimate bounds
the quadratic Hilbert value by three.  Thus no gcd-free Gotzmann input is
needed to obtain the flat `(3,3)` pair or a flat Lefschetz form.

The remaining interpolation calculation splits according to the essential
dimension.  In essential dimension two it is the honest cofactor-kernel
range-fiber calculation for the binary complete intersection.  In essential
dimension three it is the universal-residue calculation for the primitive
Hilbert--Burch `(3,3)` ideal.  The definitions below expose these two inputs
without retaining any already-discharged numerical hypotheses. -/

/-- Residual catalecticant rank three forces the flat `(3,3)` Hilbert pair.
This uses neither gcd-freeness nor a separate middle-monotonicity theorem. -/
theorem residual_flat_hilbert_pair_33_of_rank_three_unconditional
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
  let lambda := residualFunctional B p u
  have h3 : apolarHilbertValue lambda 3 3 = 3 := by
    dsimp only [lambda]
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  have h2Upper : apolarHilbertValue lambda 2 4 ≤ 3 :=
    apolarHilbertValue_two_four_le_three_of_three_three_eq_three lambda h3
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · have hpair := residual_binary_flat_hilbert_pair_33_of_rank_three
      h1 hrank
    simpa [lambda] using hpair
  · have h2Lower : 3 ≤ apolarHilbertValue lambda 2 4 :=
      three_le_apolarHilbertValue_two_four_of_one_five_eq_three lambda h1
    have h2 : apolarHilbertValue lambda 2 4 = 3 :=
      le_antisymm h2Upper h2Lower
    simpa [lambda] using And.intro h2 h3

/-- Three honest basis-multiplier lifts at every maximal residue imply the
faithful universal-residue boundary for residual rank three. -/
theorem hasGcdFreeRankThreeNonzeroUniversalResidues_of_finBasisLocalLifts
    (hlift : HasGcdFreeRankThreeFinBasisLocalLifts) :
    HasGcdFreeRankThreeNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_finBasis_mul_classes
      hu ell hflat h2
        (hlift B p u hu hfocp hli hgcdFree hrank ell hflat h2)

/-- The local linear-syzygy residue bound is an alternative to restoring a
three-element algebra basis: rank-nullity supplies three honest linear
syzygies and lower-degree realization is unconditional. -/
theorem hasGcdFreeRankThreeNonzeroUniversalResidues_of_linearSyzygyResidueBound
    (hlinear : HasGcdFreeRankThreeLinearSyzygyResidueBound) :
    HasGcdFreeRankThreeNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_hilbert_three_linearSyzygies
      hu hfocp ell hflat h2
        (hlinear B p u hu hfocp hli hgcdFree hrank ell hflat)

/-- A flat Lefschetz form exists in residual rank three without any
gcd-free or critical-point hypotheses. -/
theorem exists_residual_flatLefschetzForm_of_rank_three_unconditional
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  let lambda := residualFunctional B p u
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · exact exists_binary_flatLefschetzForm_33 lambda h1 h2 h3
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    exact exists_flatLefschetzForm_33 lambda h1three h2 h3

/-- Nonzero honest universal fibers close the entire residual rank-three
branch, independently of its binary/essential Hilbert split. -/
theorem gcdFreeRankFlatInterpolation_three_of_nonzeroUniversalResidues
    (hresidue : HasGcdFreeRankThreeNonzeroUniversalResidues) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hnonzero :=
    hresidue B p u hu hsocp.1 hli hgcdFree hrank ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_three_of_nonzeroUniversalResidues
    (hresidue : HasGcdFreeRankThreeNonzeroUniversalResidues) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_nonzeroUniversalResidues hresidue)

theorem gcdFreeRankResolution_three_of_finBasisLocalLifts
    (hlift : HasGcdFreeRankThreeFinBasisLocalLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_nonzeroUniversalResidues
    (hasGcdFreeRankThreeNonzeroUniversalResidues_of_finBasisLocalLifts hlift)

/-- Resolution route through the lower-degree honest linear syzygies. -/
theorem gcdFreeRankResolution_three_of_linearSyzygyResidueBound
    (hlinear : HasGcdFreeRankThreeLinearSyzygyResidueBound) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_nonzeroUniversalResidues
    (hasGcdFreeRankThreeNonzeroUniversalResidues_of_linearSyzygyResidueBound
      hlinear)

/-- In the essential flat `(3,3)` branch, the canonical quadratic apolar
basis is, up to a nonzero real scalar, the Hilbert--Burch minor vector of
two independent linear syzygy rows.  The saturation and exactness needed to
obtain this statement are already consequences of primitivity. -/
theorem exists_hilbertBurchMinors33_of_flat_hilbert
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ s : Fin 2 → Fin 3 → Form 1,
      LinearIndependent ℝ s ∧
      (∀ j : Fin 2,
        quadricLinearRelationMap
          (degreeTwoApolarQuadrics33 lambda h2) (s j) = 0) ∧
      HasHilbertBurchMinors33 lambda h2 s := by
  let q := degreeTwoApolarQuadrics33 lambda h2
  obtain ⟨s, hsLI, hsrel, hmNe⟩ :=
    exists_two_independent_linear_syzygies_with_nonzero_cross_33
      lambda h2 h3
  let Q : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (q i)
  let r₀ : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 0 i)
  let r₁ : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 1 i)
  have hQNe : Q ≠ 0 := by
    intro hzero
    have hqzero : q 0 = 0 := by
      apply homogenizeForm_injective 2
      simpa [Q] using congrFun hzero (0 : Fin 3)
    exact LinearIndependent.ne_zero (0 : Fin 3)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2) hqzero
  have hr₀ : koszulDot3 Q r₀ = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 0)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, r₀] using h
  have hr₁ : koszulDot3 Q r₁ = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 1)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, r₁] using h
  obtain ⟨c, hc, hcross, _hexact, _hinjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive
      (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2)
      (fun i ↦ homogenizeForm_isHomogeneous (q i))
      (fun i ↦ homogenizeForm_isHomogeneous (s 0 i))
      (fun i ↦ homogenizeForm_isHomogeneous (s 1 i))
      hQNe (by simpa [r₀, r₁] using hmNe) hr₀ hr₁
  refine ⟨s, hsLI, hsrel, c, hc, ?_⟩
  intro i
  apply homogenizeForm_injective 2
  rw [hcross i]
  fin_cases i <;>
    simp [hilbertBurchMinors, koszulCross3]

/-- Every factor cubic at a first-order critical point has a three-row
Hilbert--Burch cofactor presentation in the essential flat `(3,3)` branch.
Together with `exists_hilbertBurchMinors33_of_flat_hilbert`, this reduces the
remaining interpolation problem to exact relations of a concrete `3 × 5`
matrix of linear forms. -/
theorem exists_essentialFlat33_factorCofactors
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3) :
    ∃ a : Fin 5 → Fin 3 → Form 1,
      ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ i : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 i) (a t i) := by
  let lambda := residualFunctional B p u
  let q := degreeTwoApolarQuadrics33 lambda h2
  have hrange : LinearMap.range (quadricLinearRelationMap q) =
      leftApolarKernel lambda 3 3 :=
    range_quadricLinearRelationMap_eq_apolarKernel_33 lambda h1 h2 h3
  have huK : ∀ t : Fin 5,
      admissiblePointCubics u hu t ∈ leftApolarKernel lambda 3 3 := by
    intro t
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨t, rfl⟩)
  have hex : ∀ t : Fin 5,
      ∃ row : Fin 3 → Form 1,
        quadricLinearRelationMap q row = admissiblePointCubics u hu t := by
    intro t
    rw [← LinearMap.mem_range, hrange]
    exact huK t
  choose a ha using hex
  refine ⟨a, ?_⟩
  intro t
  rw [← ha t]
  rfl

/-- Historical saturated-chart input for the binary essential-dimension
branch.  This is not a consequence of the displayed gcd-free hypotheses:
`no_polynomialFactor_quadraticScalarMinors_of_permutation` shows that, once
the scalar row is nonzero, linear independence forces four independent
quadratic minors and rules out their simultaneous division into linear
cofactors.  The honest cofactor-kernel/range-fiber route should be used for
the unconditional branch instead. -/
def HasGcdFreeRankThreeBinarySaturatedMinors : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasGloballyUnimodularSaturatedFlat33Minors
        (hflat := hflat) a c

/-- Honest realization of precisely the principal cofactor-kernel vectors
used by the reduced range-fiber argument in the binary `(3,3)` branch.
Unlike the historical saturated-minor chart above, this predicate asks only
for the two exact-lifting families that occur in the proof: nilradical-socle
vectors and complementary-idempotent vectors. -/
def HasGcdFreeRankThreeBinaryPrincipalKernelRealization : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 →
      g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      Flat33RequiredPrincipalKernelIsHonestlyRealized hu ell hflat a c

/-- Rank-level form of the remaining binary polynomial statement.  On each
binary complete-intersection presentation, both principal cofactor-kernel
families must be generated in degree three by linear multiples of the exact
quadratic-scalar minors. -/
def HasGcdFreeRankThreeBinaryPrincipalMinorGeneration : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 →
      g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      Flat33RequiredPrincipalKernelIsGeneratedByExactLinearMinors
        (hflat := hflat) a c

/-- The pivot-quadratic form of the remaining binary polynomial statement.
For every genuine complete-intersection presentation, one nonzero entry of
the scalar cofactor row is chosen.  The only requested input is correction
of degree-five products for the five pivot quadrics
`c k • a i - c i • a k`; the scalar row is then restored explicitly. -/
def HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 →
      g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      ∃ k : Fin 5,
        c k ≠ 0 ∧
          HasFlatQuadraticDegreeFiveCorrection hflat
            (flat33ScalarPivotQuadrics a c k)

/-- Exact-generation form of the binary pivot obstruction.  Every flat
degree-five relation must be generated by invisible coefficient vectors,
scalar relations, all honest linear- and quadratic-syzygy multiples, and
the arbitrary zero-pivot column.  This remains an optional sufficient
condition: the corresponding Tor class can be nonzero in genuine binary
complete-intersection presentations. -/
def HasGcdFreeRankThreeBinaryPivotExactRelationGeneration : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 →
      g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      ∃ k : Fin 5,
        c k ≠ 0 ∧
          LinearMap.ker
              (flatQuadraticProductEvaluationMap hflat
                (flat33ScalarPivotQuadrics a c k)) ≤
            LinearMap.ker (flatRhoThreeVector hflat) ⊔
              flatQuadraticPivotExactRelationSubmodule
                (flat33ScalarPivotQuadrics a c k) k

/-- Numerical form of the pivot-quadratic boundary.  It asks that exact
degree-five products with coefficient cubics vanishing on the flat scheme
fill the image of every flat-zero pivot-quadratic product. -/
def HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing :
    Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
    ∀ (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 →
      g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      ∃ k : Fin 5,
        c k ≠ 0 ∧
          Module.finrank ℝ
              ((LinearMap.ker (flatRhoThreeVector hflat)).map
                (indexedFormMulMap (b := 3)
                  (flat33ScalarPivotQuadrics a c k))) =
            Module.finrank ℝ
              ((LinearMap.ker
                (flatQuadraticProductEvaluationMap hflat
                  (flat33ScalarPivotQuadrics a c k))).map
                (indexedFormMulMap (b := 3)
                  (flat33ScalarPivotQuadrics a c k)))

/-- Exact minor generation implies the honest principal-kernel interface. -/
theorem hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_minorGeneration
    (hgeneration : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration) :
    HasGcdFreeRankThreeBinaryPrincipalKernelRealization := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
    e g a c he hg hdecomp
  exact flat33RequiredPrincipalKernelIsHonestlyRealized_of_requiredMinorGeneration
    hu ell hflat e g a c hdecomp
      (hgeneration B p u hu hfocp hli hgcdFree hrank h1 ell hflat
        e g a c he hg hdecomp)

/-- A corrected nonzero scalar pivot realizes the entire cofactor kernel,
and hence in particular both principal families required by the reduced
binary range-fiber argument. -/
theorem hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_pivotQuadraticDegreeFiveCorrection
    (hcorrect :
      HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection) :
    HasGcdFreeRankThreeBinaryPrincipalKernelRealization := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
    e g a c he hg hdecomp
  obtain ⟨k, hk, hdegreeFive⟩ :=
    hcorrect B p u hu hfocp hli hgcdFree hrank h1 ell hflat
      e g a c he hg hdecomp
  apply flat33RequiredPrincipalKernelIsHonestlyRealized_of_full
  apply flat33CofactorKernelIsHonestlyRealized_of_scalarPivot
    hu ell hflat e g a c hdecomp k hk
  exact
    flatQuadraticKernelIsHonestlyRealized_of_degreeFiveCorrection
      hflat (flat33ScalarPivotQuadrics a c k) hdegreeFive

/-- Generation by the explicit pivot relation module supplies the
degree-five correction predicate. -/
theorem hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_exactRelationGeneration
    (hgenerate :
      HasGcdFreeRankThreeBinaryPivotExactRelationGeneration) :
    HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
    e g a c he hg hdecomp
  obtain ⟨k, hk, hrelations⟩ :=
    hgenerate B p u hu hfocp hli hgcdFree hrank h1 ell hflat
      e g a c he hg hdecomp
  refine ⟨k, hk, ?_⟩
  exact flat33ScalarPivotDegreeFiveCorrection_of_exactRelationGeneration
    hflat a c k hrelations

/-- The finite-dimensional pivot-quadratic cokernel equality is exactly the
degree-five correction predicate. -/
theorem hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_cokernelVanishing
    (hcokernel :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing) :
    HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
    e g a c he hg hdecomp
  obtain ⟨k, hk, hdim⟩ :=
    hcokernel B p u hu hfocp hli hgcdFree hrank h1 ell hflat
      e g a c he hg hdecomp
  refine ⟨k, hk, ?_⟩
  exact
    (flatQuadraticDegreeFiveCorrection_iff_finrank_eq hflat
      (flat33ScalarPivotQuadrics a c k)).2 hdim

/-- The exact residual input still missing in the genuinely ternary branch.
The primitive Hilbert--Burch construction already supplies the flat algebra;
what remains is honest nonisotropy of the universal exact cubic-syzygy
module at each maximal residue. -/
def HasGcdFreeRankThreeEssentialUniversalResidues : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat

/-- Saturated binary minors and essential Hilbert--Burch universal residues
close the complete residual rank-three flat-interpolation theorem. -/
theorem gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_residues
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialUniversalResidues) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  refine ⟨ell, hflat, ⟨?_⟩⟩
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · have hex := exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
    have hdata : Nonempty
        {x : Form 1 × Form 3 × (Fin 5 → Form 2) × (Fin 5 → ℝ) //
          ∀ t : Fin 5, (⟨u t, hu t⟩ : Form 3) =
            formMul x.1 (x.2.2.1 t) + x.2.2.2 t • x.2.1} := by
      rcases hex with ⟨e, g, a, c, _he, _hg, _hK1, _hK3, hdecomp⟩
      exact ⟨⟨(e, g, a, c), hdecomp⟩⟩
    let D := Classical.choice hdata
    let e : Form 1 := D.1.1
    let g : Form 3 := D.1.2.1
    let a : Fin 5 → Form 2 := D.1.2.2.1
    let c : Fin 5 → ℝ := D.1.2.2.2
    have hdecomp' : ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          formMul e (a t) + c t • g := by
      intro t
      simpa [admissiblePointCubics, e, g, a, c, D] using D.2 t
    exact flatSyzygyInterpolationData_of_globalSaturatedFlat33
      hu hflat e g a c hdecomp'
        (hbinary B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
          e g a c hdecomp')
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat
        (hessential B p u hu hsocp.1 hli hgcdFree hrank h1three ell hflat)

/-- The same two local algebra statements close the public rank-three
resolution interface used by the final assembly. -/
theorem gcdFreeRankResolution_three_of_saturatedMinors_and_residues
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialUniversalResidues) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_residues
      hbinary hessential)

/-- Saturated binary minors together with the lower-degree quadratic
range-loss bound close residual rank three.  In the essential branch the
range-loss theorem first supplies a nonzero honest universal residue;
SOCP strictness then upgrades it to the nonisotropic residue required by
flat interpolation. -/
theorem gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_quadraticRangeLossFour
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  refine ⟨ell, hflat, ⟨?_⟩⟩
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · have hex := exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
    have hdata : Nonempty
        {x : Form 1 × Form 3 × (Fin 5 → Form 2) × (Fin 5 → ℝ) //
          ∀ t : Fin 5, (⟨u t, hu t⟩ : Form 3) =
            formMul x.1 (x.2.2.1 t) + x.2.2.2 t • x.2.1} := by
      rcases hex with ⟨e, g, a, c, _he, _hg, _hK1, _hK3, hdecomp⟩
      exact ⟨⟨(e, g, a, c), hdecomp⟩⟩
    let D := Classical.choice hdata
    let e : Form 1 := D.1.1
    let g : Form 3 := D.1.2.1
    let a : Fin 5 → Form 2 := D.1.2.2.1
    let c : Fin 5 → ℝ := D.1.2.2.2
    have hdecomp' : ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          formMul e (a t) + c t • g := by
      intro t
      simpa [admissiblePointCubics, e, g, a, c, D] using D.2 t
    exact flatSyzygyInterpolationData_of_globalSaturatedFlat33
      hu hflat e g a c hdecomp'
        (hbinary B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
          e g a c hdecomp')
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    have hnonzero :
        HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticRangeLossFour
        hu ell hflat h1three h2
          (hessential B p u hu hsocp.1 hli hgcdFree hrank h1three
            ell hflat)
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic

/-- Rank-three resolution through saturated binary cofactors and the
essential quadratic range-loss-four condition. -/
theorem gcdFreeRankResolution_three_of_saturatedMinors_and_quadraticRangeLossFour
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_quadraticRangeLossFour
      hbinary hessential)

/-- The targeted principal-kernel realization in the binary branch, together
with essential quadratic range loss four, closes residual rank three.  This
is the replacement boundary for the incompatible saturated-minor chart. -/
theorem gcdFreeRankFlatInterpolation_three_of_principalKernel_and_quadraticRangeLossFour
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  refine ⟨ell, hflat, ⟨?_⟩⟩
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · have hex := exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
    have hdata : Nonempty
        {x : Form 1 × Form 3 × (Fin 5 → Form 2) × (Fin 5 → ℝ) //
          x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧
            ∀ t : Fin 5, (⟨u t, hu t⟩ : Form 3) =
              formMul x.1 (x.2.2.1 t) + x.2.2.2 t • x.2.1} := by
      rcases hex with ⟨e, g, a, c, he, hg, _hK1, _hK3, hdecomp⟩
      exact ⟨⟨(e, g, a, c), he, hg, hdecomp⟩⟩
    let D := Classical.choice hdata
    let e : Form 1 := D.1.1
    let g : Form 3 := D.1.2.1
    let a : Fin 5 → Form 2 := D.1.2.2.1
    let c : Fin 5 → ℝ := D.1.2.2.2
    have he : e ≠ 0 := by
      simpa [e] using D.2.1
    have hg : g ≠ 0 := by
      simpa [g] using D.2.2.1
    have hdecomp' : ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          formMul e (a t) + c t • g := by
      intro t
      simpa [admissiblePointCubics, e, g, a, c] using D.2.2.2 t
    have hprincipal : Flat33RequiredPrincipalKernelIsHonestlyRealized
        hu ell hflat a c :=
      hbinary B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
        e g a c he hg hdecomp'
    have hnonzero :
        HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat33_principalKernel
        hsymm hu hsocp ell hflat a c hprincipal
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    have hnonzero :
        HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticRangeLossFour
        hu ell hflat h1three h2
          (hessential B p u hu hsocp.1 hli hgcdFree hrank h1three
            ell hflat)
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic

/-- Public rank-three resolution through the honest principal-kernel binary
route and the essential quadratic range-loss-four route. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_quadraticRangeLossFour
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_principalKernel_and_quadraticRangeLossFour
      hbinary hessential)

/-! # Product-codimension and conormal-lift conversions -/

/-- Product codimension four is exactly the earlier range-loss-four input,
but is retained as a separate public boundary. -/
theorem hasGcdFreeRankThreeEssentialQuadraticRangeLossFour_of_productCodimensionFour
    (hproduct :
      HasGcdFreeRankThreeEssentialQuadraticProductCodimensionFour) :
    HasGcdFreeRankThreeEssentialQuadraticRangeLossFour := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
  exact
    (essentialFlat33_quadraticRangeLossFour_iff_productCodimensionFour
      hflat u hu).2
        (hproduct B p u hu hfocp hli hgcdFree hrank h1 ell hflat)

/-- The all-relations conormal-lifting input descends to its weaker
single-relation degree-two form. -/
theorem hasGcdFreeRankThreeEssentialOneQuadraticConormalLift_of_conormalLifts
    (hconormal : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    HasGcdFreeRankThreeEssentialOneQuadraticConormalLift := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 a s ha hs
  exact oneQuadraticConormalLift_of_quadraticConormalLifts a s
    (hconormal B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
      a s ha hs)

/-- The narrow augmented row-correction condition proves the conormal-lift
input by choosing arbitrary coefficient lifts and correcting their row
error inside the maximal ideal. -/
theorem hasGcdFreeRankThreeEssentialQuadraticConormalLifts_of_rowCorrection
    (hcorrect :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection) :
    HasGcdFreeRankThreeEssentialQuadraticConormalLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 a s ha hs
  exact quadraticConormalLifts_of_augmentedQuadraticRowCorrection a s
    (hcorrect B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
      a s ha hs)

/-- Vanishing of the explicit finite-dimensional augmented-row cokernel is
equivalent to the coefficient-correction boundary, hence supplies it in the
global essential branch. -/
theorem hasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection_of_cokernelVanishing
    (hcokernel :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 a s ha hs
  exact (augmentedQuadraticRowCorrection_iff_finrank_eq a s).2
    (hcokernel B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
      a s ha hs)

/-- Genuine essential `(3,3)` factor and Hilbert--Burch presentations have
augmented quadratic row-cokernel defect at most thirteen at every maximal
residue, and at most six at real residues.  This records the unconditional
strict bounds without asserting the still-open vanishing condition. -/
theorem gcdFreeRankThreeEssential_augmentedQuadraticRowCokernelDefect_bounds
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 13 ∧
      (¬ IsNonrealFlatOperatorMaximalResidue m →
        essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 6) := by
  have huCubics : LinearIndependent ℝ (admissiblePointCubics u hu) :=
    admissiblePointCubics_linearIndependent hu hli
  constructor
  · exact
      essentialFlat33_augmentedQuadraticRowCokernelDefect_le_thirteen_of_presentation
        h1 h2
          (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
          (admissiblePointCubics u hu) a s huCubics hsLI ha hs m
  · intro hreal
    exact
      essentialFlat33_augmentedQuadraticRowCokernelDefect_le_six_of_real_presentation
        h1 h2
          (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
          (admissiblePointCubics u hu) a s huCubics hsLI ha hs m hreal

/-- Product codimension four supplies the branch-specific nonzero universal
residue interface. -/
theorem hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_productCodimensionFour
    (hproduct :
      HasGcdFreeRankThreeEssentialQuadraticProductCodimensionFour) :
    HasGcdFreeRankThreeEssentialNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticProductCodimensionFour
      hu ell hflat h1 h2
        (hproduct B p u hu hfocp hli hgcdFree hrank h1 ell hflat)

/-- The blueprint-correct one-local cubic fixed-basis lifts supply the
essential nonzero universal-residue endpoint directly. -/
theorem hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneLocalCubicFinBasisLifts
    (hlifts :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    HasGcdFreeRankThreeEssentialNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  exact
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
      hu ell hflat h2
        (hlifts B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2)

/-- The two branchwise forms of the blueprint's local cubic regularity
statement give the faithful rank-three universal-residue endpoint.  This
case split uses only the unconditional fact that the first residual Hilbert
value is either two or three. -/
theorem hasGcdFreeRankThreeNonzeroUniversalResidues_of_branchwiseOneLocalCubicFinBasisLifts
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    HasGcdFreeRankThreeNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank ell hflat
  obtain ⟨h2, _h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact
      (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
        hu ell hflat h2).mp
          (hbinary B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2)
  · exact
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
        hu ell hflat h2
          (hessential B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2)

/-- One lifted nonzero conormal relation per maximal component supplies the
branch-specific nonzero universal residue interface. -/
theorem hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneConormalLift
    (hconormal : HasGcdFreeRankThreeEssentialOneQuadraticConormalLift) :
    HasGcdFreeRankThreeEssentialNonzeroUniversalResidues := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨a, ha⟩ :=
    exists_essentialFlat33_factorCofactors hu hfocp h1 h2 h3
  obtain ⟨s, _hsLI, hsrel, _hminors⟩ :=
    exists_hilbertBurchMinors33_of_flat_hilbert
      (residualFunctional B p u) h1 h2 h3
  have hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact hsrel k
  intro m
  obtain ⟨f, hfker, hfne⟩ :=
    exists_visible_quadraticSyzygy_of_oneConormalLift
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      a s hs (admissiblePointCubics u hu) ha
      (hconormal B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
        a s ha hs) m
  let c := flatRhoTwoVector hflat f
  have hcClass : c ∈ flatQuadraticSyzygyClassSpace hflat u hu := by
    exact ⟨f, hfker, rfl⟩
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, ?_⟩
  · apply Submodule.subset_span
    exact ⟨⟨c, hcUniversal⟩, rfl⟩
  · exact hfne

/-- The stronger all-relations conormal lifting predicate supplies the same
branch-specific nonzero universal residue interface. -/
theorem hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_conormalLifts
    (hconormal : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    HasGcdFreeRankThreeEssentialNonzeroUniversalResidues :=
  hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneConormalLift
    (hasGcdFreeRankThreeEssentialOneQuadraticConormalLift_of_conormalLifts
      hconormal)

/-- Existing saturated binary cofactors combine with any essential
branch-specific nonzero universal-residue theorem. -/
theorem gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_essentialNonzeroResidues
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialNonzeroUniversalResidues) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨_h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  refine ⟨ell, hflat, ⟨?_⟩⟩
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · have hex := exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
    have hdata : Nonempty
        {x : Form 1 × Form 3 × (Fin 5 → Form 2) × (Fin 5 → ℝ) //
          ∀ t : Fin 5, (⟨u t, hu t⟩ : Form 3) =
            formMul x.1 (x.2.2.1 t) + x.2.2.2 t • x.2.1} := by
      rcases hex with ⟨e, g, a, c, _he, _hg, _hK1, _hK3, hdecomp⟩
      exact ⟨⟨(e, g, a, c), hdecomp⟩⟩
    let D := Classical.choice hdata
    let e : Form 1 := D.1.1
    let g : Form 3 := D.1.2.1
    let a : Fin 5 → Form 2 := D.1.2.2.1
    let c : Fin 5 → ℝ := D.1.2.2.2
    have hdecomp' : ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          formMul e (a t) + c t • g := by
      intro t
      simpa [admissiblePointCubics, e, g, a, c, D] using D.2 t
    exact flatSyzygyInterpolationData_of_globalSaturatedFlat33
      hu hflat e g a c hdecomp'
        (hbinary B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
          e g a c hdecomp')
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    have hnonzero :=
      hessential B p u hu hsocp.1 hli hgcdFree hrank h1three ell hflat
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic

/-- Resolution boundary using saturated binary minors and essential product
codimension four. -/
theorem gcdFreeRankResolution_three_of_saturatedMinors_and_quadraticProductCodimensionFour
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential :
      HasGcdFreeRankThreeEssentialQuadraticProductCodimensionFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_essentialNonzeroResidues
      hbinary
      (hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_productCodimensionFour
        hessential))

/-- Resolution boundary using saturated binary minors and fixed-degree
essential conormal lifting. -/
theorem gcdFreeRankResolution_three_of_saturatedMinors_and_quadraticConormalLifts
    (hbinary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_saturatedMinors_and_essentialNonzeroResidues
      hbinary
      (hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_conormalLifts
        hessential))

/-- The targeted principal-kernel binary route also combines with any
branch-specific essential nonzero-residue theorem. -/
theorem gcdFreeRankFlatInterpolation_three_of_principalKernel_and_essentialNonzeroResidues
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential : HasGcdFreeRankThreeEssentialNonzeroUniversalResidues) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨_h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  refine ⟨ell, hflat, ⟨?_⟩⟩
  have h1cases :=
    residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
      (B := B) (p := p) (u := u) (by omega)
  by_cases h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2
  · have hex := exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
    have hdata : Nonempty
        {x : Form 1 × Form 3 × (Fin 5 → Form 2) × (Fin 5 → ℝ) //
          x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧
            ∀ t : Fin 5, (⟨u t, hu t⟩ : Form 3) =
              formMul x.1 (x.2.2.1 t) + x.2.2.2 t • x.2.1} := by
      rcases hex with ⟨e, g, a, c, he, hg, _hK1, _hK3, hdecomp⟩
      exact ⟨⟨(e, g, a, c), he, hg, hdecomp⟩⟩
    let D := Classical.choice hdata
    let e : Form 1 := D.1.1
    let g : Form 3 := D.1.2.1
    let a : Fin 5 → Form 2 := D.1.2.2.1
    let c : Fin 5 → ℝ := D.1.2.2.2
    have he : e ≠ 0 := by
      simpa [e] using D.2.1
    have hg : g ≠ 0 := by
      simpa [g] using D.2.2.1
    have hdecomp' : ∀ t : Fin 5,
        admissiblePointCubics u hu t =
          formMul e (a t) + c t • g := by
      intro t
      simpa [admissiblePointCubics, e, g, a, c] using D.2.2.2 t
    have hprincipal : Flat33RequiredPrincipalKernelIsHonestlyRealized
        hu ell hflat a c :=
      hbinary B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
        e g a c he hg hdecomp'
    have hnonzero :
        HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat33_principalKernel
        hsymm hu hsocp ell hflat a c hprincipal
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic
  · have h1three :
        apolarHilbertValue (residualFunctional B p u) 1 5 = 3 :=
      h1cases.resolve_left h1
    have hnonzero :=
      hessential B p u hu hsocp.1 hli hgcdFree hrank h1three ell hflat
    have hnonisotropic :
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
      hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
        hsymm hu hsocp ell hflat hnonzero
    exact flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic

/-- Resolution boundary using the principal-kernel binary route and
essential product codimension four. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_quadraticProductCodimensionFour
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential :
      HasGcdFreeRankThreeEssentialQuadraticProductCodimensionFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_principalKernel_and_essentialNonzeroResidues
      hbinary
      (hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_productCodimensionFour
        hessential))

/-- Blueprint-degree resolution boundary using the principal-kernel binary
route and one local cubic fixed-basis lift in the essential branch. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_oneLocalCubicFinBasisLifts
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_principalKernel_and_essentialNonzeroResidues
      hbinary
      (hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneLocalCubicFinBasisLifts
        hessential))

/-- Blueprint-faithful rank-three boundary: the same one-local cubic
fixed-basis lifting statement is used in both Hilbert-function branches.
No quadratic pivot correction or global principal-kernel realization is
required. -/
theorem gcdFreeRankResolution_three_of_branchwiseOneLocalCubicFinBasisLifts
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_nonzeroUniversalResidues
    (hasGcdFreeRankThreeNonzeroUniversalResidues_of_branchwiseOneLocalCubicFinBasisLifts
      hbinary hessential)

/-- Weakened lower-degree resolution boundary using the principal-kernel
binary route and one lifted essential quadratic conormal relation per
maximal component. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_oneQuadraticConormalLift
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential : HasGcdFreeRankThreeEssentialOneQuadraticConormalLift) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_principalKernel_and_essentialNonzeroResidues
      hbinary
      (hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneConormalLift
        hessential))

/-- Resolution boundary using the principal-kernel binary route and the
stronger all-relations essential conormal lifting input. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_quadraticConormalLifts
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_oneQuadraticConormalLift
    hbinary
      (hasGcdFreeRankThreeEssentialOneQuadraticConormalLift_of_conormalLifts
        hessential)

/-- Principal-kernel binary resolution with the narrow augmented quadratic
row-correction boundary in the essential branch. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_augmentedQuadraticRowCorrection
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_quadraticConormalLifts
    hbinary
      (hasGcdFreeRankThreeEssentialQuadraticConormalLifts_of_rowCorrection
        hessential)

/-- Principal-kernel binary resolution with the exact finite-dimensional
augmented-row cokernel obstruction in the essential branch. -/
theorem gcdFreeRankResolution_three_of_principalKernel_and_augmentedQuadraticRowCokernelVanishing
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_augmentedQuadraticRowCorrection
    hbinary
      (hasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection_of_cokernelVanishing
        hessential)

/-- The narrow exact-minor binary boundary paired with essential quadratic
range loss four. -/
theorem gcdFreeRankResolution_three_of_principalMinorGeneration_and_quadraticRangeLossFour
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_quadraticRangeLossFour
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_minorGeneration
      hbinary)
    hessential

/-- Sharpest current rank-three blueprint boundary: exact-minor generation
on the two principal binary families and degree-two augmented-row correction
in the essential Hilbert--Burch branch. -/
theorem gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCorrection
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_augmentedQuadraticRowCorrection
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_minorGeneration
      hbinary)
    hessential

/-- Sharp rank-three boundary in purely exact-minor/cokernel terms. -/
theorem gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCokernelVanishing
    (hbinary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCorrection
    hbinary
      (hasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection_of_cokernelVanishing
        hessential)

/-- Pivot-quadratic degree-five correction in the binary branch, paired
with essential quadratic range loss four, closes residual rank three. -/
theorem gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_quadraticRangeLossFour
    (hbinary :
      HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_quadraticRangeLossFour
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_pivotQuadraticDegreeFiveCorrection
      hbinary)
    hessential

/-- Pivot-quadratic degree-five correction paired with the narrow essential
augmented-row correction boundary. -/
theorem gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_augmentedQuadraticRowCorrection
    (hbinary :
      HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_augmentedQuadraticRowCorrection
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_pivotQuadraticDegreeFiveCorrection
      hbinary)
    hessential

/-- An optional rank-three boundary in two explicit finite-degree
correction statements: binary pivot-quadratic degree-five correction and
essential augmented-row cokernel vanishing. -/
theorem gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_augmentedQuadraticRowCokernelVanishing
    (hbinary :
      HasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_augmentedQuadraticRowCorrection
    hbinary
      (hasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection_of_cokernelVanishing
        hessential)

/-- Numerical pivot-cokernel form of the binary boundary, paired with
essential quadratic range loss four. -/
theorem gcdFreeRankResolution_three_of_pivotQuadraticCorrectionCokernelVanishing_and_quadraticRangeLossFour
    (hbinary :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing)
    (hessential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_quadraticRangeLossFour
    (hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_cokernelVanishing
      hbinary)
    hessential

/-- Rank three reduced to explicit finite-dimensional cokernel equalities in
both the binary pivot-quadratic and essential augmented-row branches. -/
theorem gcdFreeRankResolution_three_of_pivotQuadraticCorrectionCokernelVanishing_and_augmentedQuadraticRowCokernelVanishing
    (hbinary :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing)
    (hessential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_pivotQuadraticDegreeFiveCorrection_and_augmentedQuadraticRowCokernelVanishing
    (hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_cokernelVanishing
      hbinary)
    hessential

/-- Optional lower-degree rank-three boundary.  The binary branch assumes
the explicit pivot Tor-generation inclusion, which is stronger than the
blueprint and can fail; the essential branch lifts one suitable quadratic
conormal relation at each maximal component. -/
theorem gcdFreeRankResolution_three_of_pivotExactRelationGeneration_and_oneConormalLift
    (hbinary : HasGcdFreeRankThreeBinaryPivotExactRelationGeneration)
    (hessential :
      HasGcdFreeRankThreeEssentialOneQuadraticConormalLift) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_oneQuadraticConormalLift
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_pivotQuadraticDegreeFiveCorrection
      (hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_exactRelationGeneration
        hbinary))
    hessential

/-- Blueprint-degree rank-three boundary: explicit binary pivot Tor
generation paired with one local cubic fixed-basis lift in the essential
branch. -/
theorem gcdFreeRankResolution_three_of_pivotExactRelationGeneration_and_oneLocalCubicFinBasisLifts
    (hbinary : HasGcdFreeRankThreeBinaryPivotExactRelationGeneration)
    (hessential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_principalKernel_and_oneLocalCubicFinBasisLifts
    (hasGcdFreeRankThreeBinaryPrincipalKernelRealization_of_pivotQuadraticDegreeFiveCorrection
      (hasGcdFreeRankThreeBinaryPivotQuadraticDegreeFiveCorrection_of_exactRelationGeneration
        hbinary))
    hessential

end TernarySextic
