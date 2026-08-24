import TernarySextic.TernarySexticProof.EssentialFlat33SocleComponentCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The rank-one fat-point local normal form

In the embedding-dimension-two square-zero length-three case the local
algebra is `R[y,z]/(y,z)^2`.  (The curvilinear length-three algebra is a
separate higher-residue-rank chart.)  When the augmented Hilbert--Burch
matrix has residue rank one, the five-cubic base ideal has the length-five
normal form

`L = <x Q, S_3(y,z)>`.

The augmented maximal minors all vanish in this case, so it must be handled
directly.  If `ell Q = sum c_i f_i` is a binary cubic relation, the explicit
cubic-coefficient syzygy is

`(-x sigma ell, c_0 x^2 sigma, ..., c_3 x^2 sigma)`.

The first coefficient restricts to zero because products of two maximal-
ideal elements vanish, while the other four restrict to the chosen socle
element times the residue relation. -/

open scoped BigOperators

/-- The five factors in the rank-one fat-point normal form. -/
def essentialFlat33RankOneFatPointFactorFamily
    (x : Form 1) (Q : Form 2) (f : Fin 4 → Form 3) : Fin 5 → Form 3 :=
  Fin.cases (formMul x Q) f

/-- The residue relation has zero `x Q` coordinate and four constant binary
coordinates. -/
def essentialFlat33RankOneFatPointResidueRelation
    (c : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cases 0 c

/-- Explicit cubic coefficients for the exceptional rank-one fat-point
branch. -/
def essentialFlat33RankOneFatPointSyzygy
    (x sigma ell : Form 1) (c : Fin 4 → ℝ) : Fin 5 → Form 3 :=
  Fin.cases
    (-formMul x (formMul sigma ell))
    (fun i ↦ c i • formMul (formMul x x) sigma)

/-- The displayed rank-one fat-point coefficients are an exact polynomial
syzygy.  This is the non-cofactor calculation required in the residue-rank
one branch. -/
theorem essentialFlat33RankOneFatPointSyzygy_mem_kernel
    (x sigma ell : Form 1) (Q : Form 2)
    (f : Fin 4 → Form 3) (c : Fin 4 → ℝ)
    (hrel : ∑ i : Fin 4, c i • f i = formMul Q ell) :
    essentialFlat33RankOneFatPointSyzygy x sigma ell c ∈
      LinearMap.ker
        (indexedFormMulMap (b := 3)
          (essentialFlat33RankOneFatPointFactorFamily x Q f)) := by
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  have hrelVal := congrArg Subtype.val hrel
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
    formMul_val] at hrelVal
  simp only [Fin.sum_univ_four, MvPolynomial.smul_eq_C_mul] at hrelVal
  simp [essentialFlat33RankOneFatPointSyzygy,
    essentialFlat33RankOneFatPointFactorFamily,
    Fin.sum_univ_succ, formMul, MvPolynomial.smul_eq_C_mul]
  linear_combination
    (x.1 * x.1 * sigma.1) * hrelVal

/-! ## A basis-invariant rank-one normal form

For the Hilbert--Burch classification it is more natural not to choose the
five factor cubics themselves as `[xQ,f₀,…,f₃]`.  Residue rank one gives a
decomposition `gᵢ = alphaᵢ xQ + fᵢ`.  A vector `d` with
`sum dᵢ alphaᵢ = 1` and `sum dᵢ fᵢ = 0` selects the `xQ` direction.
For a visible residue relation `c`, the one extra condition needed by the
fat-point normal form is `sum cᵢ fᵢ = Q ell`.  The following formula is
then independent of any change of basis among the five factors. -/

/-- Cubic coefficients in the basis-invariant rank-one fat-point chart. -/
def essentialFlat33RankOneFatPointInvariantSyzygy
    (x sigma ell : Form 1) (c d : Fin 5 → ℝ) : Fin 5 → Form 3 :=
  fun i ↦ c i • formMul (formMul x x) sigma -
    d i • formMul x (formMul sigma ell)

/-- Exactness of the basis-invariant rank-one formula.  These hypotheses
are precisely the linear-algebra output expected from the normal form
`span(g) = ⟨xQ⟩ ⊕ S₃(y,z)`: `d` selects the first summand, while `c`
is a residue relation whose binary part is `Q ell`. -/
theorem essentialFlat33RankOneFatPointInvariantSyzygy_mem_kernel
    (g : Fin 5 → Form 3) (x sigma ell : Form 1) (Q : Form 2)
    (alpha c d : Fin 5 → ℝ) (f : Fin 5 → Form 3)
    (hnormal : ∀ i, g i = alpha i • formMul x Q + f i)
    (hcAlpha : ∑ i : Fin 5, c i * alpha i = 0)
    (hcBinary : ∑ i : Fin 5, c i • f i = formMul Q ell)
    (hdAlpha : ∑ i : Fin 5, d i * alpha i = 1)
    (hdBinary : ∑ i : Fin 5, d i • f i = 0) :
    essentialFlat33RankOneFatPointInvariantSyzygy x sigma ell c d ∈
      LinearMap.ker (indexedFormMulMap (b := 3) g) := by
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  have hcBinaryVal := congrArg Subtype.val hcBinary
  have hdBinaryVal := congrArg Subtype.val hdBinary
  have hcAlphaVal := congrArg (MvPolynomial.C : ℝ → Poly) hcAlpha
  have hdAlphaVal := congrArg (MvPolynomial.C : ℝ → Poly) hdAlpha
  simp only [Fin.sum_univ_five] at hcBinaryVal hdBinaryVal
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
    formMul_val, MvPolynomial.smul_eq_C_mul] at hcBinaryVal
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_zero,
    MvPolynomial.smul_eq_C_mul] at hdBinaryVal
  simp only [Fin.sum_univ_five, map_add, map_mul, map_zero] at hcAlphaVal
  simp only [Fin.sum_univ_five, map_add, map_mul, map_one] at hdAlphaVal
  simp [essentialFlat33RankOneFatPointInvariantSyzygy, hnormal,
    formMul, Fin.sum_univ_five, MvPolynomial.smul_eq_C_mul]
  linear_combination
    (x.1 * x.1 * sigma.1) * hcBinaryVal -
      (x.1 * sigma.1 * ell.1) * hdBinaryVal +
      (x.1 * x.1 * x.1 * sigma.1 * Q.1) * hcAlphaVal -
      (x.1 * x.1 * sigma.1 * ell.1 * Q.1) * hdAlphaVal

/-- Restriction of the explicit syzygy is the prescribed socle scalar times
the constant residue relation. -/
theorem flatRhoThreeVector_essentialFlat33RankOneFatPointSyzygy
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (x sigma ell : Form 1) (c : Fin 4 → ℝ)
    (sigmaA : FlatOperatorAlgebra hflat)
    (hhead : flatRhoThree hflat
      (-formMul x (formMul sigma ell)) = 0)
    (hsocleRepresentative : flatRhoThree hflat
      (formMul (formMul x x) sigma) = sigmaA) :
    flatRhoThreeVector hflat
        (essentialFlat33RankOneFatPointSyzygy x sigma ell c) =
      fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat)
        (essentialFlat33RankOneFatPointResidueRelation c i) * sigmaA := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change flatRhoThree hflat
        (-formMul x (formMul sigma ell)) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) 0 * sigmaA
    calc
      flatRhoThree hflat (-formMul x (formMul sigma ell)) = 0 := hhead
      _ = algebraMap ℝ (FlatOperatorAlgebra hflat) 0 * sigmaA := by
        simpa only [map_zero] using (zero_mul sigmaA).symm
  · change flatRhoThree hflat
        (c j • formMul (formMul x x) sigma) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c j) * sigmaA
    rw [map_smul, hsocleRepresentative]
    exact Algebra.smul_def (c j) sigmaA

/-- In the fat-point chart the two restriction identities used above follow
from choosing `x` with residue one and `sigma` as the socle representative.
The remaining transverse parameter `ell` lies in the maximal ideal, so its
product with the socle vanishes. -/
theorem essentialFlat33RankOneFatPoint_restrictionIdentities
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigmaA : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigmaA ∈ m.asIdeal.annihilator)
    (x sigma ell : Form 1)
    (hx : flatRhoOne hflat x = 1)
    (hsigmaRepresentative : flatRhoOne hflat sigma = sigmaA)
    (hell : flatRhoOne hflat ell ∈ m.asIdeal) :
    flatRhoThree hflat (-formMul x (formMul sigma ell)) = 0 ∧
      flatRhoThree hflat (formMul (formMul x x) sigma) = sigmaA := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  have hzero : flatRhoOne hflat sigma * flatRhoOne hflat ell = 0 := by
    rw [hsigmaRepresentative]
    simpa only [smul_eq_mul] using
      (Submodule.mem_annihilator.mp hsigmaSocle _ hell)
  have hzeroX :
      (flatRhoOne hflat sigma * flatRhoOne hflat ell) *
        flatRhoOne hflat x = 0 := by
    calc
      (flatRhoOne hflat sigma * flatRhoOne hflat ell) *
          flatRhoOne hflat x = 0 * flatRhoOne hflat x := by rw [hzero]
      _ = 0 := (instCommRingFlatOperatorAlgebra hflat).zero_mul _
  constructor
  · have hcomm : formMul x (formMul sigma ell) =
        formMul (formMul sigma ell) x :=
      Subtype.ext (formMul_comm x (formMul sigma ell))
    rw [map_neg, hcomm, flatRhoThree_formMul, flatRhoTwo_formMul,
      neg_eq_zero]
    exact hzeroX
  · rw [flatRhoThree_formMul, flatRhoTwo_formMul, hx,
      hsigmaRepresentative]
    ring

/-- Restriction computation for the basis-invariant rank-one formula. -/
theorem flatRhoThreeVector_essentialFlat33RankOneFatPointInvariantSyzygy
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (x sigma ell : Form 1) (c d : Fin 5 → ℝ)
    (sigmaA : FlatOperatorAlgebra hflat)
    (hhead : flatRhoThree hflat
      (-formMul x (formMul sigma ell)) = 0)
    (hsocleRepresentative : flatRhoThree hflat
      (formMul (formMul x x) sigma) = sigmaA) :
    flatRhoThreeVector hflat
        (essentialFlat33RankOneFatPointInvariantSyzygy x sigma ell c d) =
      fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * sigmaA := by
  funext i
  change flatRhoThree hflat
      (c i • formMul (formMul x x) sigma -
        d i • formMul x (formMul sigma ell)) = _
  have htail : flatRhoThree hflat (formMul x (formMul sigma ell)) = 0 := by
    rw [map_neg] at hhead
    exact neg_eq_zero.mp hhead
  rw [map_sub, map_smul, map_smul, hsocleRepresentative, htail,
    smul_zero, sub_zero, Algebra.smul_def]
  rfl

/-- The basis-invariant normal form supplies one honest socle-localized
class without changing the given five-factor basis. -/
theorem essentialFlat33RankOneFatPointInvariant_socleClass_mem_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (x sigma ell : Form 1) (Q : Form 2)
    (alpha c d : Fin 5 → ℝ) (f : Fin 5 → Form 3)
    (hnormal : ∀ i, admissiblePointCubics u hu i =
      alpha i • formMul x Q + f i)
    (hcAlpha : ∑ i : Fin 5, c i * alpha i = 0)
    (hcBinary : ∑ i : Fin 5, c i • f i = formMul Q ell)
    (hdAlpha : ∑ i : Fin 5, d i * alpha i = 1)
    (hdBinary : ∑ i : Fin 5, d i • f i = 0)
    (sigmaA : FlatOperatorAlgebra hflat)
    (hhead : flatRhoThree hflat
      (-formMul x (formMul sigma ell)) = 0)
    (hsocleRepresentative : flatRhoThree hflat
      (formMul (formMul x x) sigma) = sigmaA) :
    (fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * sigmaA) ∈
      flatCubicSyzygyClassSpace hflat u hu := by
  let v := essentialFlat33RankOneFatPointInvariantSyzygy x sigma ell c d
  refine ⟨v, ?_, ?_⟩
  · exact essentialFlat33RankOneFatPointInvariantSyzygy_mem_kernel
      (admissiblePointCubics u hu) x sigma ell Q alpha c d f
      hnormal hcAlpha hcBinary hdAlpha hdBinary
  · exact flatRhoThreeVector_essentialFlat33RankOneFatPointInvariantSyzygy
      hflat x sigma ell c d sigmaA hhead hsocleRepresentative

/-- Pointwise square-zero endpoint in the basis-invariant rank-one chart.
This is the form suited to a Hilbert--Burch residue-rank classification: it
does not reorder the five factors and assumes only the two direct-sum
coefficient identities for `c` and `d`. -/
theorem essentialFlat33_rankOneFatPointInvariant_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigmaA : FlatOperatorAlgebra hflat)
    (hsigmaA : sigmaA ≠ 0)
    (hsigmaSocle : sigmaA ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigmaA ^ 2 = 0)
    (x sigma ell : Form 1) (Q : Form 2)
    (alpha c d : Fin 5 → ℝ) (f : Fin 5 → Form 3)
    (hx : flatRhoOne hflat x = 1)
    (hsigmaRepresentative : flatRhoOne hflat sigma = sigmaA)
    (hell : flatRhoOne hflat ell ∈ m.asIdeal)
    (hnormal : ∀ i, admissiblePointCubics u hu i =
      alpha i • formMul x Q + f i)
    (hcAlpha : ∑ i : Fin 5, c i * alpha i = 0)
    (hcBinary : ∑ i : Fin 5, c i • f i = formMul Q ell)
    (hdAlpha : ∑ i : Fin 5, d i * alpha i = 1)
    (hdBinary : ∑ i : Fin 5, d i • f i = 0)
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzFactor : essentialFlat33AugmentedFactorPart z.1 = fun i ↦
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c i)) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m sigmaA ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨hhead, hsocleRepresentative⟩ :=
    essentialFlat33RankOneFatPoint_restrictionIdentities
      hflat m sigmaA hsigmaSocle x sigma ell hx hsigmaRepresentative hell
  apply essentialFlat33_squareZero_good_of_one_honest_class
    hu L hflat h2 a s m sigmaA hsigmaA hsigmaSocle hsigmaSq z hzVisible
  have hclass :=
    essentialFlat33RankOneFatPointInvariant_socleClass_mem_classSpace
      hu L hflat x sigma ell Q alpha c d f hnormal hcAlpha hcBinary
        hdAlpha hdBinary sigmaA hhead hsocleRepresentative
  have hzFactorSigma :
      essentialFlat33AugmentedFactorPart (sigmaA • z.1) = fun i ↦
        sigmaA * algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) := by
    funext i
    change sigmaA * z.1 (factorColumnEmbedding i) = _
    rw [show z.1 (factorColumnEmbedding i) =
        algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) by
      exact congrFun hzFactor i]
  rw [hzFactorSigma]
  simpa only [mul_comm] using hclass

/-- The explicit rank-one normal-form syzygy gives one honest
socle-localized flat class. -/
theorem essentialFlat33RankOneFatPoint_socleClass_mem_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (x sigma ell : Form 1) (Q : Form 2)
    (f : Fin 4 → Form 3) (c : Fin 4 → ℝ)
    (hnormal : admissiblePointCubics u hu =
      essentialFlat33RankOneFatPointFactorFamily x Q f)
    (hrel : ∑ i : Fin 4, c i • f i = formMul Q ell)
    (sigmaA : FlatOperatorAlgebra hflat)
    (hhead : flatRhoThree hflat
      (-formMul x (formMul sigma ell)) = 0)
    (hsocleRepresentative : flatRhoThree hflat
      (formMul (formMul x x) sigma) = sigmaA) :
    (fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat)
      (essentialFlat33RankOneFatPointResidueRelation c i) * sigmaA) ∈
      flatCubicSyzygyClassSpace hflat u hu := by
  let v := essentialFlat33RankOneFatPointSyzygy x sigma ell c
  refine ⟨v, ?_, ?_⟩
  · rw [hnormal]
    exact essentialFlat33RankOneFatPointSyzygy_mem_kernel
      x sigma ell Q f c hrel
  · exact flatRhoThreeVector_essentialFlat33RankOneFatPointSyzygy
      hflat x sigma ell c sigmaA hhead hsocleRepresentative

/-- Complete pointwise bridge for the exceptional rank-one square-zero
normal form.  Once the local augmented relation has the displayed constant
factor residue, the explicit polynomial identity supplies the one honest
class, and the real-socle theorem supplies all three flat multipliers. -/
theorem essentialFlat33_rankOneFatPoint_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigmaA : FlatOperatorAlgebra hflat)
    (hsigmaA : sigmaA ≠ 0)
    (hsigmaSocle : sigmaA ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigmaA ^ 2 = 0)
    (x sigma ell : Form 1) (Q : Form 2)
    (f : Fin 4 → Form 3) (c : Fin 4 → ℝ)
    (hnormal : admissiblePointCubics u hu =
      essentialFlat33RankOneFatPointFactorFamily x Q f)
    (hrel : ∑ i : Fin 4, c i • f i = formMul Q ell)
    (hhead : flatRhoThree hflat
      (-formMul x (formMul sigma ell)) = 0)
    (hsocleRepresentative : flatRhoThree hflat
      (formMul (formMul x x) sigma) = sigmaA)
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzFactor : essentialFlat33AugmentedFactorPart z.1 = fun i ↦
      algebraMap ℝ (FlatOperatorAlgebra hflat)
        (essentialFlat33RankOneFatPointResidueRelation c i)) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m sigmaA ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  apply essentialFlat33_squareZero_good_of_one_honest_class
    hu L hflat h2 a s m sigmaA hsigmaA hsigmaSocle hsigmaSq z hzVisible
  have hclass := essentialFlat33RankOneFatPoint_socleClass_mem_classSpace
    hu L hflat x sigma ell Q f c hnormal hrel sigmaA hhead
      hsocleRepresentative
  have hzFactorSigma :
      essentialFlat33AugmentedFactorPart (sigmaA • z.1) = fun i ↦
        sigmaA * algebraMap ℝ (FlatOperatorAlgebra hflat)
          (essentialFlat33RankOneFatPointResidueRelation c i) := by
    funext i
    change sigmaA * z.1 (factorColumnEmbedding i) = _
    rw [show z.1 (factorColumnEmbedding i) =
        algebraMap ℝ (FlatOperatorAlgebra hflat)
          (essentialFlat33RankOneFatPointResidueRelation c i) by
      exact congrFun hzFactor i]
  rw [hzFactorSigma]
  simpa only [mul_comm] using hclass

/-- Coordinate-normalized version of the rank-one fat-point endpoint.  Unlike
the preceding theorem, it does not assume either cubic restriction identity:
both are consequences of the unit/maximal-ideal/socle data of the local
chart. -/
theorem essentialFlat33_rankOneFatPoint_goodSocleLocalRelation_of_representatives
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigmaA : FlatOperatorAlgebra hflat)
    (hsigmaA : sigmaA ≠ 0)
    (hsigmaSocle : sigmaA ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigmaA ^ 2 = 0)
    (x sigma ell : Form 1) (Q : Form 2)
    (f : Fin 4 → Form 3) (c : Fin 4 → ℝ)
    (hx : flatRhoOne hflat x = 1)
    (hsigmaRepresentative : flatRhoOne hflat sigma = sigmaA)
    (hell : flatRhoOne hflat ell ∈ m.asIdeal)
    (hnormal : admissiblePointCubics u hu =
      essentialFlat33RankOneFatPointFactorFamily x Q f)
    (hrel : ∑ i : Fin 4, c i • f i = formMul Q ell)
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzFactor : essentialFlat33AugmentedFactorPart z.1 = fun i ↦
      algebraMap ℝ (FlatOperatorAlgebra hflat)
        (essentialFlat33RankOneFatPointResidueRelation c i)) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m sigmaA ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨hhead, hsocleRepresentative⟩ :=
    essentialFlat33RankOneFatPoint_restrictionIdentities
      hflat m sigmaA hsigmaSocle x sigma ell hx hsigmaRepresentative hell
  exact essentialFlat33_rankOneFatPoint_goodSocleLocalRelation
    hu L hflat h2 a s m sigmaA hsigmaA hsigmaSocle hsigmaSq
      x sigma ell Q f c hnormal hrel hhead hsocleRepresentative
      z hzVisible hzFactor

end TernarySextic
