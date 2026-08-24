import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedPivotCorrection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Socle-adapted pivot persistence in binary flat `(3,3)`

Blueprint Lemma 3.2 chooses a *suitable* nonzero residue relation at each
local component.  It does not first make an arbitrary choice of a visible
relation and then assert that this prescribed relation lifts.  The latter
is formally stronger, and cannot be justified by a global correction
surjectivity claim because the ambient degree-five restriction map can
have a Tor obstruction.

This file records the faithful existential formulation.  The local
relation and its three basis lifts are chosen together.  The existing
scalar-pivot conversion then turns those lifts into an honest universal
cubic-syzygy class of the five factor cubics.
-/

/-- At a given maximal component and socle scalar, choose a visible
cofactor relation for which the three flat-basis multiples have exact
pivot-quadratic lifts.  This is the finite-dimensional content of the
binary instance of blueprint Lemma 3.2. -/
def HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (_hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
        IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
          ∀ j : Fin 3,
            ∃ w : Fin 5 → Form 3,
              w ∈ LinearMap.ker
                  (indexedFormMulMap (b := 3)
                    (flat33ScalarPivotQuadrics a c k)) ∧
                flatRhoThreeVector hflat w = fun i ↦
                  flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                    leftMulVector sigma z i

/-! ## The exact selected obstruction

For a pivot row `q`, honest cubic relations have a well-defined restriction
image in the five coefficient copies of the flat algebra.  A prescribed
local vector lifts exactly when its class modulo this image vanishes.  This
is the selected, rather than full-cokernel, Tor obstruction.
-/

/-- Restrictions of honest cubic-coefficient relations of the pivot
quadrics. -/
def binaryFlat33PivotCubicRestrictionImage
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  (LinearMap.ker (indexedFormMulMap (b := 3) q)).map
    (flatRhoThreeVector hflat)

/-- The selected obstruction for one prescribed flat coefficient vector:
it is the assertion that the vector lies outside the restriction image of
honest pivot relations. -/
def binaryFlat33PivotCubicRestrictionObstruction
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2)
    (d : Fin 5 → FlatOperatorAlgebra hflat) : Prop :=
  d ∉ binaryFlat33PivotCubicRestrictionImage hflat q

/-- Vanishing of the selected obstruction is exactly existence of an
honest pivot-quadratic relation with the prescribed flat restriction. -/
theorem binaryFlat33_not_pivotCubicRestrictionObstruction_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    ¬ binaryFlat33PivotCubicRestrictionObstruction hflat q d ↔
      ∃ w : Fin 5 → Form 3,
        w ∈ LinearMap.ker (indexedFormMulMap (b := 3) q) ∧
          flatRhoThreeVector hflat w = d := by
  rw [binaryFlat33PivotCubicRestrictionObstruction, not_not]
  constructor
  · rintro ⟨w, hw, hwd⟩
    exact ⟨w, hw, hwd⟩
  · rintro ⟨w, hw, hwd⟩
    exact ⟨w, hw, hwd⟩

/-- The previous fixed-choice persistence predicate is precisely
vanishing of the obstruction on the arbitrarily selected relation. -/
theorem binaryFlat33_socleSelectedPivotLifts_iff_obstructionVanishing
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) :
    HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
        hu ell hflat h2 a c k ↔
      ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
        (sigma : FlatOperatorAlgebra hflat),
        sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
        ∀ j : Fin 3,
          ¬ binaryFlat33PivotCubicRestrictionObstruction hflat
            (flat33ScalarPivotQuadrics a c k)
            (fun i ↦
              flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                leftMulVector sigma
                  (binaryFlat33SelectedLocalCofactorRelation
                    hflat a c m) i) := by
  constructor
  · intro hlift m sigma hsigma hsigmaSocle j
    apply (binaryFlat33_not_pivotCubicRestrictionObstruction_iff
      hflat (flat33ScalarPivotQuadrics a c k) _).2
    exact hlift m sigma hsigma hsigmaSocle j
  · intro hzero m sigma hsigma hsigmaSocle j
    exact (binaryFlat33_not_pivotCubicRestrictionObstruction_iff
      hflat (flat33ScalarPivotQuadrics a c k) _).1
        (hzero m sigma hsigma hsigmaSocle j)

/-- Faithful Lemma 3.2 formulation: at each local component it is enough
that the visible residue-kernel space meet the zero locus of the three
selected obstruction classes.  Requiring the same for an arbitrary
`Classical.choose` relation is an unjustified strengthening. -/
theorem binaryFlat33_socleAdaptedPivotLifts_iff_exists_obstructionZero
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) :
    HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
        hu ell hflat h2 a c k ↔
      ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
        (sigma : FlatOperatorAlgebra hflat),
        sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
          ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
            IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
              ∀ j : Fin 3,
                ¬ binaryFlat33PivotCubicRestrictionObstruction hflat
                  (flat33ScalarPivotQuadrics a c k)
                  (fun i ↦
                    flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                      leftMulVector sigma z i) := by
  constructor
  · intro hlift m sigma hsigma hsigmaSocle
    obtain ⟨z, hzVisible, hzLift⟩ :=
      hlift m sigma hsigma hsigmaSocle
    refine ⟨z, hzVisible, ?_⟩
    intro j
    apply (binaryFlat33_not_pivotCubicRestrictionObstruction_iff
      hflat (flat33ScalarPivotQuadrics a c k) _).2
    exact hzLift j
  · intro hzero m sigma hsigma hsigmaSocle
    obtain ⟨z, hzVisible, hzZero⟩ :=
      hzero m sigma hsigma hsigmaSocle
    refine ⟨z, hzVisible, ?_⟩
    intro j
    exact (binaryFlat33_not_pivotCubicRestrictionObstruction_iff
      hflat (flat33ScalarPivotQuadrics a c k) _).1 (hzZero j)

/-! ## An ambient selected restriction obstruction

The following four independent quadrics are the pivot row of the gcd-free
five-plane

`(x³, x²y, x²z, xy², y³)`

at the last column.  On the curvilinear length-three scheme
`x = y³ = 0`, the socle coefficient `y²z` in the `y²` column cannot be
the restriction of an exact pivot relation: the pure `y⁴z` coefficient
of the product would be nonzero.  This is the concrete polynomial Tor
class which rules out any appeal to full pivot-restriction surjectivity.
It does not by itself assert that this coefficient vector is a permitted
visible cofactor relation under all the local CI hypotheses; the adapted
predicate above isolates that remaining compatibility question exactly.
-/

/-- The four-quadratic pivot row `(x²,xy,xz,y²,0)`. -/
def binaryFlat33CurvilinearObstructionPivotQuadrics : Fin 5 → Form 2 :=
  ![formMul (variableLinearForm 0) (variableLinearForm 0),
    formMul (variableLinearForm 0) (variableLinearForm 1),
    formMul (variableLinearForm 0) homogenizingLinearForm,
    formMul (variableLinearForm 1) (variableLinearForm 1),
    0]

/-- Any exact cubic relation of `(x²,xy,xz,y²,0)` has zero `y²z`
coefficient in its `y²` coordinate.  Thus a prescribed vector with a
nonzero such coefficient is an ambient selected obstruction class. -/
theorem coeff_ySq_of_mem_binaryFlat33CurvilinearObstructionPivotKernel_eq_zero
    (w : Fin 5 → Form 3)
    (hw : w ∈ LinearMap.ker
      (indexedFormMulMap (b := 3)
        binaryFlat33CurvilinearObstructionPivotQuadrics)) :
    MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 2) (w 3).1 = 0 := by
  have hproduct := LinearMap.mem_ker.mp hw
  rw [indexedFormMulMap_apply] at hproduct
  have hproductVal := congrArg Subtype.val hproduct
  have hpoly :
      MvPolynomial.X 0 * MvPolynomial.X 0 * (w 0).1 +
          MvPolynomial.X 0 * MvPolynomial.X 1 * (w 1).1 +
        MvPolynomial.X 0 * (w 2).1 +
      MvPolynomial.X 1 * MvPolynomial.X 1 * (w 3).1 = 0 := by
    simpa [Fin.sum_univ_five,
      binaryFlat33CurvilinearObstructionPivotQuadrics, formMul,
      variableLinearForm, homogenizingLinearForm] using hproductVal
  have hcoeff := congrArg
    (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 4)) hpoly
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hcoeff
  have hzero0 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 4)
      (MvPolynomial.X 0 * MvPolynomial.X 0 * (w 0).1) = 0 := by
    rw [mul_assoc, MvPolynomial.coeff_X_mul']
    simp
  have hzero1 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 4)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * (w 1).1) = 0 := by
    rw [mul_assoc, MvPolynomial.coeff_X_mul']
    simp
  have hzero2 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 4)
      (MvPolynomial.X 0 * (w 2).1) = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    simp
  have hshift : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 4)
      (MvPolynomial.X 1 * MvPolynomial.X 1 * (w 3).1) =
        MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 2) (w 3).1 := by
    have hexp : Finsupp.single (1 : Fin 2) 4 -
          Finsupp.single (1 : Fin 2) 1 -
          Finsupp.single (1 : Fin 2) 1 =
        Finsupp.single (1 : Fin 2) 2 := by
      ext i
      fin_cases i <;> simp
    have hsupport : (1 : Fin 2) ∈
        (Finsupp.single (1 : Fin 2) 4 -
          Finsupp.single (1 : Fin 2) 1).support := by
      simp [Finsupp.mem_support_iff]
    rw [mul_assoc, MvPolynomial.coeff_X_mul']
    simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    rw [MvPolynomial.coeff_X_mul']
    rw [if_pos hsupport, hexp]
    simp
  rw [hzero0, hzero1, hzero2, hshift, zero_add, zero_add, zero_add] at hcoeff
  exact hcoeff

/-- In particular there is no exact pivot relation whose fourth
coefficient has nonzero `y²z` coefficient. -/
theorem no_binaryFlat33CurvilinearObstructionPivotLift_of_coeff_ySq_ne_zero
    (w : Fin 5 → Form 3)
    (hySq : MvPolynomial.coeff
      (Finsupp.single (1 : Fin 2) 2) (w 3).1 ≠ 0) :
    w ∉ LinearMap.ker
      (indexedFormMulMap (b := 3)
        binaryFlat33CurvilinearObstructionPivotQuadrics) := by
  intro hw
  exact hySq
    (coeff_ySq_of_mem_binaryFlat33CurvilinearObstructionPivotKernel_eq_zero
      w hw)

/-- A socle-adapted pivot lift gives a nonzero universal cubic-syzygy
class.  This is the exact conclusion used by the local Hessian argument;
no arbitrary preselected relation and no full pivot correction cokernel is
involved. -/
theorem exists_visible_universal_binaryFlat33SocleClass_of_adaptedPivotLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
      IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
        leftMulVector sigma z ≠ 0 ∧
          leftMulVector sigma z ∈
            universalFlatCubicSyzygySubmodule hflat u hu := by
  obtain ⟨z, hzVisible, hzLift⟩ :=
    hlift m sigma hsigma hsigmaSocle
  let d : Fin 5 → FlatOperatorAlgebra hflat := leftMulVector sigma z
  have hdNe : d ≠ 0 :=
    leftMulVector_ne_zero_of_maximalResidue_ne_zero
      m sigma hsigma hsigmaSocle z hzVisible.2
  have hdKernel : d ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    have hsigmaZ : sigma • z ∈
        LinearMap.ker (flat33CofactorRelationMap a c) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle
          z hzVisible.1
    simpa only [Pi.smul_apply, smul_eq_mul] using hsigmaZ
  refine ⟨z, hzVisible, hdNe, ?_⟩
  apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
    hu ell hflat
    (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
    (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrd : (fun i ↦ r * d i) ∈
      LinearMap.ker (flat33CofactorRelationMap a c) :=
    (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem r hdKernel
  obtain ⟨w, hwKernel, hwRho⟩ := hzLift j
  obtain ⟨v, hvKernel, hvRho⟩ :=
    exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
      hu ell hflat e g a c hdecomp k hk (fun i ↦ r * d i) hrd w
        (LinearMap.mem_ker.mp hwKernel) hwRho
  exact ⟨v, hvKernel, hvRho⟩

/-- A consequence retaining only the nonzero universal class, convenient
for consumers which do not need its socle-factorization witness. -/
theorem exists_nonzero_universal_binaryFlat33SocleClass_of_adaptedPivotLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat,
      d ≠ 0 ∧ d ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
  obtain ⟨z, _hzVisible, hzNe, hzUniversal⟩ :=
    exists_visible_universal_binaryFlat33SocleClass_of_adaptedPivotLifts
      hu ell hflat h2 e g a c hdecomp k hk hlift m sigma hsigma
        hsigmaSocle
  exact ⟨leftMulVector sigma z, hzNe, hzUniversal⟩

/-! ## SOCP bridge

The adapted statement is intentionally socle-level.  At an SOCP its
nonzero universal class first kills the nilradical.  Complementary
idempotents in the resulting reduced Artinian algebra then turn the same
adapted lift into the nonzero-residue one-local endpoint.
-/

/-- SOCP Hessian strictness kills the nilradical from the adapted socle
class.  Keeping the witness as `sigma * z` is essential here. -/
theorem flatOperator_nilradical_eq_bot_of_binaryFlat33_adaptedPivotLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k) :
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
  obtain ⟨z, _hzVisible, hzNe, hzUniversal⟩ :=
    exists_visible_universal_binaryFlat33SocleClass_of_adaptedPivotLifts
      hu ell hflat h2 e g a c hdecomp k hk hlift m sigma hsigma
        hsigmaSocle
  have hzClass : leftMulVector sigma z ∈
      flatCubicSyzygyClassSpace hflat u hu := by
    simpa only [one_mul] using
      hzUniversal (1 : FlatOperatorAlgebra hflat)
  have hzero := idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat m.asIdeal sigma hsigmaM hsigmaSocle z hzClass
  exact hzNe hzero

/-- Once the SOCP has forced reducedness, a complementary idempotent has
unit residue at the selected local component, so the adapted universal
class is exactly the blueprint one-local cubic lift. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_adaptedPivotLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  have hnil :=
    flatOperator_nilradical_eq_bot_of_binaryFlat33_adaptedPivotLifts
      hB hu hsocp ell hflat h2 e g a c hdecomp k hk hlift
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
  obtain ⟨eIdem, heIdem, hm⟩ := hsplit m
  let sigma : FlatOperatorAlgebra hflat := 1 - eIdem
  obtain ⟨hsigma, hsigmaSocle, hsigmaResidue⟩ :=
    one_sub_idempotent_selectedSocle_data m eIdem heIdem hm
  obtain ⟨z, hzVisible, _hzNe, hzUniversal⟩ :=
    exists_visible_universal_binaryFlat33SocleClass_of_adaptedPivotLifts
      hu ell hflat h2 e g a c hdecomp k hk hlift m sigma hsigma
        hsigmaSocle
  let d := leftMulVector sigma z
  have hdResidue : maximalResidueVector m d = maximalResidueVector m z :=
    hsigmaResidue z
  refine ⟨d, ?_, ?_⟩
  · rw [hdResidue]
    exact hzVisible.2
  · intro j
    exact hzUniversal
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)

/-- Rank-level version of the blueprint-faithful binary persistence
statement.  Unlike `HasGcdFreeRankThreeBinarySocleSelectedPivotCorrection`,
the visible relation is existentially adapted to the local socle class. -/
def HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence : Prop :=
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
      ∃ k : Fin 5, c k ≠ 0 ∧
        HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
          hu ell hflat h2 a c k

/-- Honest rank-level bridge: adapted persistence supplies the binary
one-local branch at the SOCP use site.  This is deliberately not stated as
an implication to the FOCP-only rank predicate, since a socle scalar in a
nonreduced flat algebra can have zero maximal residue before Hessian
strictness eliminates the nilradical. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleAdaptedPivotPersistence
    (hpersist : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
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
  obtain ⟨k, hk, hlift⟩ :=
    hpersist B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat h2 h3
      e g a c he hg hdecomp
  exact
    binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_adaptedPivotLifts
      hB hu hsocp ell hflat h2 e g a c hdecomp k hk hlift

/-- The adapted binary persistence plugs directly into the rank-three
resolution at its SOCP branch, together with the existing selected
essential-branch premise. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedPivotPersistence_and_essentialSelectedKernelSquareUpgrade
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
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
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleAdaptedPivotPersistence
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

/-- Rank-three resolution phrased at the faithful adapted binary boundary. -/
theorem gcdFreeRankResolution_three_of_binarySocleAdaptedPivotPersistence_and_essentialSelectedKernelSquareUpgrade
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedPivotPersistence_and_essentialSelectedKernelSquareUpgrade
      hbinary hessential)

/-- Variant pairing the adapted binary branch with the exact existential
essential local obstruction criterion. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedPivotPersistence_and_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hessentialSelected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts :=
    hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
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
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleAdaptedPivotPersistence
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

/-- Rank-three resolution using adapted binary persistence and the faithful
visible-good essential local relation premise. -/
theorem gcdFreeRankResolution_three_of_binarySocleAdaptedPivotPersistence_and_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedPivotPersistence_and_essentialVisibleGoodLocalRelation
      hbinary hessential)

end TernarySextic
