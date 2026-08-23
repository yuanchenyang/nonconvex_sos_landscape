import TernarySextic.TernarySexticProof.BinaryFlat33OneLocalizedCubicSyzygyLift
import TernarySextic.TernarySexticProof.BinaryFlat33QuadraticCorrectionCokernel
import TernarySextic.TernarySexticProof.EssentialFlat33SocleSelectedKernelSquare

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # A selected binary `(3,3)` cofactor relation

This is the binary analogue of the socle-selected essential reduction.  We
fix one visible relation in the two-row complete-intersection presentation
at each maximal component.  After the flat algebra has split, that one
relation has an exact algebra-valued lift.  Cubic coefficient lifts of its
three basis multiples satisfy two concrete polynomial constraints: their
quadratic-cofactor product vanishes in the flat algebra, and their scalar
cofactor sum belongs to the cubic apolar kernel.

We deliberately do not ask that every cofactor relation lift, nor that a
pivot/Tor cokernel vanish.  The final predicate below retains only these
three selected coefficient vectors.
-/

/-- A binary cofactor vector visible at one maximal component. -/
def IsBinaryFlat33VisibleLocalCofactorRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 5 → FlatOperatorAlgebra hflat) : Prop :=
  (∀ j : Fin 2, flat33CofactorRelationMap a c z j ∈ m.asIdeal) ∧
    maximalResidueVector m z ≠ 0

/-- The residue two-row kernel has dimension at least three, hence supplies
one visible relation before any regularity or splitting input. -/
theorem exists_binaryFlat33_visibleLocalCofactorRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
      IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let D := LinearMap.ker
    (twoRowRelationMap (maximalResidueFlat33CofactorMatrix a c m))
  have hDpos : 0 < Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) D := by
    have hDthree := finrank_ker_twoRowRelationMap_ge_three
      (maximalResidueFlat33CofactorMatrix a c m)
    exact lt_of_lt_of_le (by decide : 0 < 3) hDthree
  obtain ⟨d, hdne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDpos
  obtain ⟨z, hzResidue⟩ := exists_maximalResidueVector_eq m d.1
  refine ⟨z, ?_, ?_⟩
  · intro j
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)
      (x := flat33CofactorRelationMap a c z j)).mp
    change flatMaximalResidueQuotientMk hflat m
      (flat33CofactorRelationMap a c z j) = 0
    have hreduce :=
      twoRowRelationMap_maximalResidueVector_flat33 a c m z j
    rw [hzResidue] at hreduce
    rw [← hreduce]
    exact congrFun (LinearMap.mem_ker.mp d.2) j
  · rw [hzResidue]
    intro hdZero
    exact hdne (Subtype.ext hdZero)

/-- Fix one visible binary local relation. -/
def binaryFlat33SelectedLocalCofactorRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 5 → FlatOperatorAlgebra hflat :=
  Classical.choose
    (exists_binaryFlat33_visibleLocalCofactorRelation hflat a c m)

theorem binaryFlat33SelectedLocalCofactorRelation_visible
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m
      (binaryFlat33SelectedLocalCofactorRelation hflat a c m) :=
  Classical.choose_spec
    (exists_binaryFlat33_visibleLocalCofactorRelation hflat a c m)

/-- Once maximal ideals are direct factors, the fixed visible relation has
an exact lift with the same nonzero residue. -/
theorem exists_binaryFlat33_selectedExactCofactorRelation_of_split
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat,
      d ∈ LinearMap.ker (flat33CofactorRelationMap a c) ∧
        maximalResidueVector m d = maximalResidueVector m
          (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∧
        maximalResidueVector m d ≠ 0 := by
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hz := binaryFlat33SelectedLocalCofactorRelation_visible hflat a c m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have hzKernel : twoRowRelationMap
      (maximalResidueFlat33CofactorMatrix a c m)
        (maximalResidueVector m z) = 0 := by
    funext j
    rw [twoRowRelationMap_maximalResidueVector_flat33]
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr (hz.1 j)
  obtain ⟨d, hd, hdResidue⟩ :=
    exists_exact_flat33CofactorRelation_same_residue_of_split
      a c hsplit m (maximalResidueVector m z) hzKernel
  exact ⟨d, LinearMap.mem_ker.mpr hd, hdResidue,
    hdResidue.symm ▸ hz.2⟩

/-- The two honest polynomial constraints forced on a cubic coefficient
lift of an exact binary cofactor relation.  This is the sharp CI-shaped
landing statement available without a degree-five saturation theorem. -/
theorem binaryFlat33_coefficientLift_has_selectedCILanding
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (v : Fin 5 → Form 3)
    (hv : flatRhoThreeVector hflat v = d) :
    v ∈ LinearMap.ker (flatQuadraticProductEvaluationMap hflat a) ∧
      (∑ i : Fin 5, c i • v i) ∈
        LinearMap.ker (flatRhoThree hflat) := by
  have hdRows := LinearMap.mem_ker.mp hd
  constructor
  · rw [LinearMap.mem_ker, flatQuadraticProductEvaluationMap_apply]
    have hrow := congrFun hdRows 0
    change (∑ i : Fin 5, d i * flatRhoTwo hflat (a i)) = 0 at hrow
    change (fun i ↦ flatRhoThree hflat (v i)) = d at hv
    calc
      (∑ i : Fin 5,
          flatRhoThree hflat (v i) * flatRhoTwo hflat (a i)) =
          ∑ i : Fin 5, d i * flatRhoTwo hflat (a i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [congrFun hv i]
      _ = 0 := hrow
  · rw [LinearMap.mem_ker, map_sum]
    have hrow := congrFun hdRows 1
    change (∑ i : Fin 5,
      d i * flatRhoOne hflat (c i • ell)) = 0 at hrow
    simp only [map_smul, Algebra.smul_def]
    have hrow' : (∑ i : Fin 5,
        algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * d i) = 0 := by
      simpa only [map_smul, flatRhoOne_ell, Algebra.smul_def,
        mul_one, mul_comm] using hrow
    change (fun i ↦ flatRhoThree hflat (v i)) = d at hv
    calc
      (∑ i : Fin 5,
          algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) *
            flatRhoThree hflat (v i)) =
          ∑ i : Fin 5,
            algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * d i := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [congrFun hv i]
      _ = 0 := hrow'

/-- Only the three fixed basis multiples of the fixed local cofactor
relation must cross from the explicit CI-shaped landing constraints to
`L · (I_Z)_3`.  No assertion is made about arbitrary cofactor relations. -/
def HasBinaryFlat33SelectedCofactorProductUpgrade
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (d : Fin 5 → FlatOperatorAlgebra hflat),
    d ∈ LinearMap.ker (flat33CofactorRelationMap a c) →
    maximalResidueVector m d = maximalResidueVector m
      (binaryFlat33SelectedLocalCofactorRelation hflat a c m) →
    ∀ (j : Fin 3) (v : Fin 5 → Form 3),
      flatRhoThreeVector hflat v = (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i) →
      v ∈ LinearMap.ker (flatQuadraticProductEvaluationMap hflat a) →
      (∑ i : Fin 5, c i • v i) ∈
          LinearMap.ker (flatRhoThree hflat) →
        indexedFormMulMap (admissiblePointCubics u hu) v ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat))

/-- Split exact lifting plus the selected CI-product upgrade supplies the
blueprint-faithful binary one-local cubic lifts. -/
theorem hasBinaryFlat33OneLocalCubicFinBasisLifts_of_selectedCofactorProductUpgrade
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat))
    (hupgrade : HasBinaryFlat33SelectedCofactorProductUpgrade
      hu ell hflat h2 a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  intro m
  obtain ⟨d, hd, hdResidue, hdne⟩ :=
    exists_binaryFlat33_selectedExactCofactorRelation_of_split
      a c hsplit m
  refine ⟨d, hdne, ?_⟩
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  choose v hv using fun i : Fin 5 ↦
    flatRhoThree_surjective hflat (r * d i)
  have hvRho : flatRhoThreeVector hflat v = fun i ↦ r * d i := by
    funext i
    exact hv i
  have hrd : (fun i ↦ r * d i) ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    exact (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem r hd
  have hvLanding := binaryFlat33_coefficientLift_has_selectedCILanding
    a c (fun i ↦ r * d i) hrd v hvRho
  have hvProduct := hupgrade m d hd hdResidue j v hvRho
    hvLanding.1 hvLanding.2
  have hvClass :=
    (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat v).mpr hvProduct
  obtain ⟨f, hfKernel, hfRho⟩ := hvClass
  exact ⟨f, hfKernel, hfRho.trans hvRho⟩

/-! ## The sharper socle-selected route

For the actual SOCP argument no split assumption is needed at the
regularity boundary.  A socle scalar annihilates the two row values of the
fixed visible relation, making its scalar multiple exact. -/

/-- Only the socle multiple of the fixed visible binary relation must be an
honest universal cubic-syzygy class. -/
def HasBinaryFlat33SocleSelectedCubicRestrictionLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      leftMulVector sigma
          (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
        universalFlatCubicSyzygySubmodule hflat u hu

/-- The precise three-section product upgrade for socle multiples of the
fixed relation.  The two CI landing hypotheses are automatic consequences
of the exact cofactor rows; retaining them avoids enlarging the claim to an
arbitrary intersection or all-relation surjectivity. -/
def HasBinaryFlat33SocleSelectedCofactorProductUpgrade
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
    ∀ (j : Fin 3) (v : Fin 5 → Form 3),
      let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
      flatRhoThreeVector hflat v = (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          leftMulVector sigma z i) →
      v ∈ LinearMap.ker (flatQuadraticProductEvaluationMap hflat a) →
      (∑ i : Fin 5, c i • v i) ∈
          LinearMap.ker (flatRhoThree hflat) →
        indexedFormMulMap (admissiblePointCubics u hu) v ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat))

/-- The selected product upgrade supplies the universal honest socle class.
The proof constructs only the three basis coefficient lifts. -/
theorem binaryFlat33_socleSelectedCubicRestrictionLifts_of_productUpgrade
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hupgrade : HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c) :
    HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c := by
  intro m sigma hsigma hsigmaSocle
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hzLocal := binaryFlat33SelectedLocalCofactorRelation_visible
    hflat a c m
  have hd : leftMulVector sigma z ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    have hsigmaZ : sigma • z ∈
        LinearMap.ker (flat33CofactorRelationMap a c) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle
          z hzLocal.1
    simpa only [Pi.smul_apply, smul_eq_mul] using hsigmaZ
  apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
    hu ell hflat
    (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
    (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  let d := leftMulVector sigma z
  choose v hv using fun i : Fin 5 ↦
    flatRhoThree_surjective hflat (r * d i)
  have hvRho : flatRhoThreeVector hflat v = fun i ↦ r * d i := by
    funext i
    exact hv i
  have hrd : (fun i ↦ r * d i) ∈
      LinearMap.ker (flat33CofactorRelationMap a c) :=
    (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem r hd
  have hvLanding := binaryFlat33_coefficientLift_has_selectedCILanding
    a c (fun i ↦ r * d i) hrd v hvRho
  have hvProduct := hupgrade m sigma hsigma hsigmaSocle j v hvRho
    hvLanding.1 hvLanding.2
  have hvClass :=
    (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat v).mpr hvProduct
  rw [hvRho] at hvClass
  exact hvClass

/-- A selected binary socle class is nonzero because the chosen local
relation has nonzero residue. -/
theorem exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_binarySelectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hselected : HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector sigma z ≠ 0 ∧
        leftMulVector sigma z ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hzLocal := binaryFlat33SelectedLocalCofactorRelation_visible
    hflat a c m
  have hzUniversal := hselected m sigma hsigma hsigmaSocle
  refine ⟨z, leftMulVector_ne_zero_of_maximalResidue_ne_zero
    m sigma hsigma hsigmaSocle z hzLocal.2, ?_⟩
  simpa only [one_mul] using
    hzUniversal (1 : FlatOperatorAlgebra hflat)

/-- SOCP Hessian strictness kills the nilradical using only the fixed binary
socle-selected relation. -/
theorem flatOperator_nilradical_eq_bot_of_binaryFlat33_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hselected : HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c) :
    nilradical (FlatOperatorAlgebra hflat) = ⊥ := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  by_contra hnil
  obtain ⟨m, sigma, hsigma, hsigmaNil, hsigmaSocle⟩ :=
    @exists_nonzero_mem_ideal_maximalSocle_of_artinian
      (FlatOperatorAlgebra hflat) commRingR artinianR
      (nilradical (FlatOperatorAlgebra hflat)) hnil
  have hsigmaM : sigma ∈ m.asIdeal := by
    letI : m.asIdeal.IsPrime := m.isMaximal.isPrime
    exact nilradical_le_prime m.asIdeal hsigmaNil
  obtain ⟨z, hzNe, hzClass⟩ :=
    exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_binarySelectedLifts
      hu ell hflat a c hselected m sigma hsigma hsigmaSocle
  have hzero := idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat m.asIdeal sigma hsigmaM hsigmaSocle z hzClass
  exact hzNe hzero

/-- After nilradical elimination, the same selected theorem applied to the
complementary idempotent supplies the required three local basis lifts. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hselected : HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  have hnil := flatOperator_nilradical_eq_bot_of_binaryFlat33_selectedLifts
    hB hu hsocp ell hflat a c hselected
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  have hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat) :=
    @hasIdempotentGeneratedMaximalIdeals_of_nilradical_eq_bot
      (FlatOperatorAlgebra hflat) commRingR artinianR hnil
  intro m
  obtain ⟨e, he, hm⟩ := hsplit m
  let sigma : FlatOperatorAlgebra hflat := 1 - e
  obtain ⟨hsigma, hsigmaSocle, hsigmaResidue⟩ :=
    one_sub_idempotent_selectedSocle_data m e he hm
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  let d := leftMulVector sigma z
  have hdResidue : maximalResidueVector m d = maximalResidueVector m z :=
    hsigmaResidue z
  have hdUniversal := hselected m sigma hsigma hsigmaSocle
  refine ⟨d, ?_, ?_⟩
  · rw [hdResidue]
    exact (binaryFlat33SelectedLocalCofactorRelation_visible
      hflat a c m).2
  · intro j
    exact hdUniversal
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)

/-! ## Rank-level bridge

The existing rank-level binary endpoint is deliberately formulated for
every FOCP, before SOCP strictness is available.  Accordingly the following
rank predicate keeps direct-factor splitting explicit, alongside the sole
selected polynomial upgrade.  At the later SOCP use site the splitting
factor can instead be supplied by the nilradical-socle Hessian argument.
-/

/-- Split-free rank-level binary regularity boundary.  It quantifies only
the socle multiples of the fixed visible relation in a genuine `(1,3)`
complete-intersection presentation. -/
def HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade : Prop :=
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
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
        HasBinaryFlat33SocleSelectedCofactorProductUpgrade
          hu ell hflat h2 a c

/-- At an SOCP, the split-free selected rank theorem supplies the faithful
binary one-local endpoint by the nilradical/Hessian route above. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleSelectedProductUpgrade
    (hupgrade :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  obtain ⟨e, g, a, c, he, hg, _hK1, _hK3, hdecomp⟩ :=
    exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
  have hlocalUpgrade : HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c :=
    hupgrade B p u hu hsocp.1 hli hgcdFree hrank h1
      ell hflat h2 h3 e g a c he hg hdecomp
  have hselected : HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c :=
    binaryFlat33_socleSelectedCubicRestrictionLifts_of_productUpgrade
      hu ell hflat h2 a c hlocalUpgrade
  exact binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_selectedLifts
    hB hu hsocp ell hflat h2 a c hselected

/-- Split-free selected binary regularity and selected essential `K² → LK`
regularity close residual rank three. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialSelectedKernelSquareUpgrade
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hessentialSelected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts :=
    hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_selectedKernelSquareUpgrade
      hessential
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleSelectedProductUpgrade
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · exact
        essentialFlat33_nonzeroUniversalResidues_of_gcdFreeSelectedTheorem
          hessentialSelected hsymm hu hsocp hli hgcdFree hrank h1 h2 h3
            ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialSelectedKernelSquareUpgrade
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialSelectedKernelSquareUpgrade
      hbinary hessential)

/-- Rank-level binary selected condition, restricted to genuine `(1,3)`
complete-intersection factor/cofactor presentations.  The polynomial part
is only `HasBinaryFlat33SelectedCofactorProductUpgrade`; the adjacent split
factor records the algebraic base-change input required by the FOCP-level
one-local endpoint. -/
def HasGcdFreeRankThreeBinarySelectedSplitCofactorProductUpgrade : Prop :=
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
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
        HasIdempotentGeneratedMaximalIdeals (FlatOperatorAlgebra hflat) ∧
          HasBinaryFlat33SelectedCofactorProductUpgrade
            hu ell hflat h2 a c

/-- The genuine CI presentation theorem and the selected rank predicate
supply the binary one-local cubic fixed-basis endpoint. -/
theorem hasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts_of_selectedSplitCofactorProductUpgrade
    (hselected :
      HasGcdFreeRankThreeBinarySelectedSplitCofactorProductUpgrade) :
    HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
  obtain ⟨_h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨e, g, a, c, he, hg, _hK1, _hK3, hdecomp⟩ :=
    exists_binaryFlat33_factorCofactors hu hfocp h1 h3
  have hdata := hselected B p u hu hfocp hli hgcdFree hrank h1
    ell hflat h2 e g a c he hg hdecomp
  exact
    hasBinaryFlat33OneLocalCubicFinBasisLifts_of_selectedCofactorProductUpgrade
      hu ell hflat h2 a c hdata.1 hdata.2

end TernarySextic
