import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCofactorProduct
import TernarySextic.TernarySexticProof.EssentialFlat33CubicKernelPersistence
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedBezout
import TernarySextic.TernarySexticProof.BinaryFlat33SaturatedMinorObstruction
import TernarySextic.TernarySexticProof.EssentialFlat33SocleComponentCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The exact product-space obstruction in the binary `(3,3)` branch

The socle-selected binary endpoint asks only for a very small family of
coefficient vectors.  The usual cubic-kernel persistence equality is a
stronger statement, but it closes that endpoint immediately.  This file
records the implication and, more importantly, shows that the stronger
degree-six correction assertion is *equivalent* to the concrete product
equality `L K₃ = L S₃`.  Thus no hidden map-theoretic obstruction remains
between the two formulations.
-/

/-! ## The one missing multiplier direction -/

/-- In the binary Hilbert branch the degree-one flat classes form exactly a
two-dimensional subspace. -/
theorem finrank_range_flatRhoOne_eq_two_of_hilbert_one_two
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (LinearMap.range (flatRhoOne hflat)) = 2 := by
  have hker : Module.finrank ℝ
      (LinearMap.ker (flatRhoOne hflat)) = 1 := by
    rw [ker_flatRhoOne_eq_leftApolarKernel]
    exact finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1
  have hnullity := (flatRhoOne hflat).finrank_range_add_finrank_ker
  have hnullity' :
      Module.finrank ℝ (LinearMap.range (flatRhoOne hflat)) + 1 = 3 := by
    calc
      _ = Module.finrank ℝ (LinearMap.range (flatRhoOne hflat)) +
          Module.finrank ℝ (LinearMap.ker (flatRhoOne hflat)) := by rw [hker]
      _ = Module.finrank ℝ (Form 1) := hnullity
      _ = 3 := finrank_form_one
  omega

/-- Hence in the binary `(3,3)` branch a raw quadratic relation cannot be
made universal merely by choosing linear representatives: the flat algebra
has one additional real direction. -/
theorem not_surjective_flatRhoOne_of_hilbert_two_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    ¬ Function.Surjective (flatRhoOne hflat) := by
  intro hsurj
  have hrangeTop : LinearMap.range (flatRhoOne hflat) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdim := congrArg
    (fun W : Submodule ℝ (FlatOperatorAlgebra hflat) ↦
      Module.finrank ℝ W) hrangeTop
  change Module.finrank ℝ (LinearMap.range (flatRhoOne hflat)) =
    Module.finrank ℝ (⊤ : Submodule ℝ (FlatOperatorAlgebra hflat)) at hdim
  rw [finrank_range_flatRhoOne_eq_two_of_hilbert_one_two hflat h1,
    finrank_top, finrank_flatOperatorAlgebra, h2] at hdim
  omega

/-! ## Why the saturated divided-minor chart cannot close this branch -/

/-- For an independent genuine `(1,3)` presentation, any nonzero scalar
pivot rules out the common-factor-with-linear-quotients clause of the
saturated Flat33 Bézout certificate.  Thus that older chart is not merely
stronger than the selected-socle route: it is incompatible with the data of
this branch. -/
theorem not_hasSaturatedFlat33BezoutIdentity_of_independent_scalarPivot
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g) :
    ¬ HasSaturatedFlat33BezoutIdentity ell a c := by
  intro hbezout
  obtain ⟨h, D, _r, _hh, hfactor, _hidentity⟩ := hbezout
  apply no_polynomialFactor_quadraticScalarMinors_of_permutation
    (admissiblePointCubics u hu) e g a c
      (by
        simpa [admissiblePointCubics, cubicSubmodule] using
          linearIndependent_uCubic hu hli)
      sigma hc hdecomp
  exact ⟨h, D, hfactor⟩

/-- Gcd-freeness supplies the nonzero scalar pivot, so every actual
independent gcd-free `(1,3)` presentation refutes the saturated Flat33
Bézout certificate. -/
theorem not_hasSaturatedFlat33BezoutIdentity_of_gcdFree
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (he : e ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g) :
    ¬ HasSaturatedFlat33BezoutIdentity ell a c := by
  have heVal : e.1 ≠ 0 := by
    intro hzero
    exact he (Subtype.ext hzero)
  obtain ⟨i, hi⟩ := exists_scalarCofactor_ne_zero_of_gcdFree
    hu e g a c heVal hdecomp hgcdFree
  let sigma : Equiv.Perm (Fin 5) := Equiv.swap 4 i
  have hsigma : c (sigma 4) ≠ 0 := by
    simpa [sigma] using hi
  exact not_hasSaturatedFlat33BezoutIdentity_of_independent_scalarPivot
    hu hli ell e g a c sigma hsigma hdecomp

/-! ## Raw minors with a represented local multiplier -/

/-- A single flat multiplier that has a linear representative can multiply
an exact quadratic-coefficient relation without leaving coefficient degree
three.  Unlike the older universal theorem, this pointwise form does not
assume that `flatRhoOne` is surjective. -/
theorem leftMul_flatRhoTwoVector_mem_cubicSyzygyClassSpace_of_quadraticSyzygy
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (s : Fin 5 → Form 2)
    (hs : s ∈ LinearMap.ker
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    (r : FlatOperatorAlgebra hflat) (x : Form 1)
    (hx : flatRhoOne hflat x = r) :
    leftMulVector r (flatRhoTwoVector hflat s) ∈
      flatCubicSyzygyClassSpace hflat u hu := by
  let f : Fin 5 → Form 3 := formMulCoefficientVector s x
  have hf : f ∈ LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) :=
    formMulCoefficientVector_mem_kernel
      (admissiblePointCubics u hu) s x hs
  refine ⟨f, hf, ?_⟩
  funext i
  change flatRhoThree hflat (formMul (s i) x) =
    r * flatRhoTwo hflat (s i)
  rw [flatRhoThree_formMul, hx]
  exact (instCommRingFlatOperatorAlgebra hflat).mul_comm _ _

/-- Specialization to the canonical raw quadratic-scalar minor relation.
It shows precisely which part of the raw-minor route is unconditional: any
linear-representable multiple of a raw minor class is honest in degree
three. -/
theorem leftMul_flatRhoTwoVector_quadraticScalarMinor_mem_cubicSyzygyClassSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (i j k : Fin 5)
    (r : FlatOperatorAlgebra hflat) (x : Form 1)
    (hx : flatRhoOne hflat x = r) :
    leftMulVector r
        (flatRhoTwoVector hflat
          (quadraticScalarMinorSyzygy a c i j k)) ∈
      flatCubicSyzygyClassSpace hflat u hu := by
  apply
    leftMul_flatRhoTwoVector_mem_cubicSyzygyClassSpace_of_quadraticSyzygy
      hu ell hflat (quadraticScalarMinorSyzygy a c i j k)
        (quadraticScalarMinorSyzygy_mem_kernel
          e g a c (admissiblePointCubics u hu) hdecomp i j k)
      r x hx

/-- Any displayed finite sum of linearly represented raw-minor classes is
an honest cubic-syzygy class.  This is the concrete degree-three target for
the remaining local interpolation argument. -/
theorem mem_cubicSyzygyClassSpace_of_eq_sum_rawQuadraticScalarMinors
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (x : Fin 5 → Fin 5 → Fin 5 → Form 1)
    (hd : d = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      leftMulVector (flatRhoOne hflat (x i j k))
        (flatRhoTwoVector hflat
          (quadraticScalarMinorSyzygy a c i j k))) :
    d ∈ flatCubicSyzygyClassSpace hflat u hu := by
  rw [hd]
  apply Submodule.sum_mem
  intro i _hi
  apply Submodule.sum_mem
  intro j _hj
  apply Submodule.sum_mem
  intro k _hk
  exact
    leftMul_flatRhoTwoVector_quadraticScalarMinor_mem_cubicSyzygyClassSpace
      hu ell hflat e g a c hdecomp i j k
        (flatRhoOne hflat (x i j k)) (x i j k) rfl

/-- A fully explicit raw-minor interpolation statement implies the selected
binary product upgrade.  Unlike the saturated chart, it does not demand a
common factor of all minors.  The sole remaining datum is, for each chosen
socle vector and each of the three flat basis multipliers, a degree-three
decomposition into linearly multiplied raw quadratic minor relations. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_of_rawMinorDecompositions
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (hraw : ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (sigma : FlatOperatorAlgebra hflat),
      sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∀ j : Fin 3,
        ∃ x : Fin 5 → Fin 5 → Fin 5 → Form 1,
          let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
          (fun i ↦
              flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                leftMulVector sigma z i) =
            ∑ i : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              leftMulVector (flatRhoOne hflat (x i k l))
                (flatRhoTwoVector hflat
                  (quadraticScalarMinorSyzygy a c i k l))) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c := by
  intro m sigma hsigma hsigmaSocle j v
  dsimp only
  intro hvRho _hvQuadratic _hvScalar
  obtain ⟨x, hx⟩ := hraw m sigma hsigma hsigmaSocle j
  have hclass : (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
        leftMulVector sigma
          (binaryFlat33SelectedLocalCofactorRelation hflat a c m) i) ∈
      flatCubicSyzygyClassSpace hflat u hu :=
    mem_cubicSyzygyClassSpace_of_eq_sum_rawQuadraticScalarMinors
      hu ell hflat e g a c hdecomp _ x hx
  have hvClass : flatRhoThreeVector hflat v ∈
      flatCubicSyzygyClassSpace hflat u hu := by
    rw [hvRho]
    exact hclass
  exact
    (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat v).mp hvClass

/-- Degree-six coefficient correction is exactly cubic-kernel product
persistence.  The reverse implication was already used by the essential
branch; the forward implication follows because the unrestricted
coefficient image is precisely `L S₃`. -/
theorem flatCubicDegreeSixCorrection_iff_cubicKernelPersistence
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasFlatCubicDegreeSixCorrection hflat u hu ↔
      HasEssentialFlat33CubicKernelPersistence B p hu := by
  constructor
  · intro hcorrect
    unfold HasEssentialFlat33CubicKernelPersistence
    apply le_antisymm
    · exact submoduleProduct_mono le_rfl le_top
    · have hrange : LinearMap.range
          (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) =
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (⊤ : Submodule ℝ (Form 3)) := by
        rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
        simp only [Submodule.pi_top, Submodule.map_top]
      unfold HasFlatCubicDegreeSixCorrection at hcorrect
      rw [hrange, map_rankOneCoefficientKernel_eq_product,
        ker_flatRhoThree] at hcorrect
      exact hcorrect
  · exact flatCubicDegreeSixCorrection_of_cubicKernelPersistence
      hu ell hflat

/-- The full product-space persistence equality implies the selected
binary socle/cofactor upgrade.  None of the local socle or CI landing
hypotheses are needed once every unrestricted factor product already has
an invisible-coefficient representative. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_of_cubicKernelPersistence
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hpersist : HasEssentialFlat33CubicKernelPersistence B p hu) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c := by
  intro m sigma hsigma hsigmaSocle j v
  dsimp only
  intro hvRho hvQuadratic hvScalar
  rw [ker_flatRhoThree, hpersist]
  exact range_indexedFormMulMap_le_submoduleProduct
    (admissiblePointCubics u hu) ⟨v, rfl⟩

/-- Conversely, an honest universal lift of the one selected socle class
already proves the selected product upgrade.  The two CI landing hypotheses
in the product formulation are consequences used to construct the class in
the other direction; they impose no additional obstruction once the class
itself is known to be universal. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_of_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hselected : HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c := by
  intro m sigma hsigma hsigmaSocle j v
  dsimp only
  intro hvRho _hvQuadratic _hvScalar
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hclass : (fun i ↦ r * leftMulVector sigma z i) ∈
      flatCubicSyzygyClassSpace hflat u hu :=
    hselected m sigma hsigma hsigmaSocle r
  have hvClass : flatRhoThreeVector hflat v ∈
      flatCubicSyzygyClassSpace hflat u hu := by
    rw [hvRho]
    exact hclass
  exact
    (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat v).mp hvClass

/-- The selected product and selected universal-class formulations are
equivalent.  This is the sharp local boundary: proving the binary branch no
longer requires the stronger equality `L K₃ = L S₃`, nor realization of
the whole two-row cofactor kernel. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_iff_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
        hu ell hflat h2 a c ↔
      HasBinaryFlat33SocleSelectedCubicRestrictionLifts
        hu ell hflat a c := by
  constructor
  · exact binaryFlat33_socleSelectedCubicRestrictionLifts_of_productUpgrade
      hu ell hflat h2 a c
  · exact binaryFlat33_socleSelectedCofactorProductUpgrade_of_selectedLifts
      hu ell hflat h2 a c

/-! ## The local length-three / visible-linear-syzygy branch -/

/-- Over a real residue, the selected binary socle class is universal as soon
as that one class has an honest cubic-syzygy lift.  Thus the local real
length-three branch does not require three separate flat-basis lifts. -/
theorem binaryFlat33_selectedSocle_mem_universal_of_real_oneClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hzClass : leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  exact mem_universalFlatCubicSyzygySubmodule_of_socle_real_oneClass
    hu ell hflat m sigma hsigmaSocle hreal
      (binaryFlat33SelectedLocalCofactorRelation hflat a c m) hzClass

/-- A nonzero square-zero selected socle element in the three-dimensional
binary flat algebra lies over a real residue.  Consequently one honest
cubic lift of the selected class is already universal.  This is the direct
formal consequence of the local `ℝ[t]/(t³)` pattern available from the
current component-classification API. -/
theorem binaryFlat33_selectedSocle_mem_universal_of_squareZero_oneClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hzClass : leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  apply binaryFlat33_selectedSocle_mem_universal_of_real_oneClass
    hu ell hflat a c m sigma hsigmaSocle
  · exact not_nonrealResidue_of_nonzero_squareZero_socle
      h2 m sigma hsigma hsigmaSocle hsigmaSq
  · exact hzClass

/-- If an honest linear syzygy has the same residue as the selected local
cofactor relation, then every socle multiple of the selected relation is
already universal.  Equality only in the residue field is enough: their
difference lies in the maximal ideal and is killed by the socle scalar.

This is the exact endpoint needed after a curvilinear local length-three
classification produces a linear syzygy with the prescribed residue. -/
theorem binaryFlat33_selectedSocle_mem_universal_of_linearSyzygy_sameResidue
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (s : LinearMap.ker (factorLinearSyzygyMap u hu))
    (hresidue : maximalResidueVector m
        (flatRhoOneVector hflat (s : Fin 5 → Form 1)) =
      maximalResidueVector m
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m)) :
    leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  let q : Fin 5 → FlatOperatorAlgebra hflat :=
    flatRhoOneVector hflat (s : Fin 5 → Form 1)
  let z : Fin 5 → FlatOperatorAlgebra hflat :=
    binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hqUniversal : q ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
    apply flatRhoOneVector_mem_universal_of_linearSyzygy hu hflat
    rw [LinearMap.mem_ker]
    change factorLinearSyzygyMap u hu (s : Fin 5 → Form 1) = 0
    exact s.property
  have hsigmaEq : leftMulVector sigma q = leftMulVector sigma z := by
    funext i
    have hi := congrFun hresidue i
    have hdiff : q i - z i ∈ m.asIdeal := by
      apply (Submodule.Quotient.eq m.asIdeal).mp
      exact hi
    have hzero : sigma * (q i - z i) = 0 := by
      simpa only [smul_eq_mul] using
        (Submodule.mem_annihilator.mp hsigmaSocle _ hdiff)
    calc
      sigma * q i = sigma * ((q i - z i) + z i) := by
        exact congrArg (fun w : FlatOperatorAlgebra hflat ↦ sigma * w)
          (sub_add_cancel (q i) (z i)).symm
      _ = sigma * (q i - z i) + sigma * z i :=
        mul_add sigma (q i - z i) (z i)
      _ = sigma * z i := by
        rw [hzero]
        exact zero_add _
  rw [← hsigmaEq]
  intro r
  have hr := hqUniversal (r * sigma)
  simpa only [leftMulVector, mul_assoc] using hr

/-- A prescribed-residue linear syzygy at every maximal component closes
the selected binary product upgrade.  The hypothesis is the concrete
classification consequence still needed in the local length-three branch;
there is no additional degree-six product condition. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_of_linearSyzygyResidueLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hlinear : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
        maximalResidueVector m
            (flatRhoOneVector hflat (s : Fin 5 → Form 1)) =
          maximalResidueVector m
            (binaryFlat33SelectedLocalCofactorRelation hflat a c m)) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c := by
  apply binaryFlat33_socleSelectedCofactorProductUpgrade_of_selectedLifts
    hu ell hflat h2 a c
  intro m sigma _hsigma hsigmaSocle
  obtain ⟨s, hs⟩ := hlinear m
  exact
    binaryFlat33_selectedSocle_mem_universal_of_linearSyzygy_sameResidue
      hu ell hflat a c m sigma hsigmaSocle s hs

/-! ## Bypassing the arbitrary selected cofactor relation -/

/-- For the faithful binary local-lifting endpoint, no alignment with the
arbitrarily selected cofactor relation is needed.  Any honest global linear
syzygy with nonzero residue is already a nonzero universal residue, and the
existing binary equivalence supplies its three cubic basis multiples. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_nonzero_linearSyzygyResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hvisible : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
        maximalResidueVector m
          (flatRhoOneVector hflat (s : Fin 5 → Form 1)) ≠ 0) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  rw [binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues]
  intro m
  obtain ⟨s, hs⟩ := hvisible m
  let q : Fin 5 → FlatOperatorAlgebra hflat :=
    flatRhoOneVector hflat (s : Fin 5 → Form 1)
  have hqUniversal : q ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
    apply flatRhoOneVector_mem_universal_of_linearSyzygy hu hflat
    rw [LinearMap.mem_ker]
    change factorLinearSyzygyMap u hu (s : Fin 5 → Form 1) = 0
    exact s.property
  refine ⟨maximalResidueVector m q, ?_, hs⟩
  apply Submodule.subset_span
  exact ⟨⟨q, hqUniversal⟩, rfl⟩

/-- Rank-level binary local lifting from the correspondingly weak raw
nonvanishing statement.  Unlike the selected-product rank predicate, this
premise asks only that the residue image of the honest global linear-syzygy
kernel be nonzero at each maximal component. -/
theorem hasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts_of_nonzero_linearSyzygyResidues
    (hvisible :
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
        (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
        (m : MaximalSpectrum (FlatOperatorAlgebra hflat)),
        ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
          maximalResidueVector m
            (flatRhoOneVector hflat (s : Fin 5 → Form 1)) ≠ 0) :
    HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2
  apply
    binaryFlat33_oneLocalCubicFinBasisLifts_of_nonzero_linearSyzygyResidues
      hu ell hflat h2
  exact hvisible B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2

/-- Rank-level closure from the precise prescribed-residue linear-syzygy
statement.  This exposes the remaining binary local-classification lemma
without packaging it as a new opaque predicate. -/
theorem hasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade_of_linearSyzygyResidueLifts
    (hlinear :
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
        (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
        (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
        (e : Form 1) (g : Form 3)
        (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
        e ≠ 0 → g ≠ 0 →
        (∀ t : Fin 5,
          admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
        ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
          ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
            maximalResidueVector m
                (flatRhoOneVector hflat (s : Fin 5 → Form 1)) =
              maximalResidueVector m
                (binaryFlat33SelectedLocalCofactorRelation
                  hflat a c m)) :
    HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  apply
    binaryFlat33_socleSelectedCofactorProductUpgrade_of_linearSyzygyResidueLifts
      hu ell hflat h2 a c
  exact hlinear B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp

/-- Rank-level binary selected regularity follows from the concrete
cubic-kernel product equality in the binary Hilbert branch.  This theorem
uses a raw universally quantified equality rather than introducing another
opaque rank predicate. -/
theorem hasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade_of_cubicKernelPersistence
    (hpersist :
      ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
      ∀ (hu : IsAdmissiblePoint u),
      IsFOCP B p u →
      LinearIndependent ℝ u →
      ¬ FactorCubicsHaveCommonLinearFactor u →
      Module.finrank ℝ
          (LinearMap.range (catalecticantMap B p u)) = 3 →
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
      HasEssentialFlat33CubicKernelPersistence B p hu) :
    HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  exact binaryFlat33_socleSelectedCofactorProductUpgrade_of_cubicKernelPersistence
    hu ell hflat h2 a c
      (hpersist B p u hu hfocp hli hgcdFree hrank h1)

end TernarySextic
