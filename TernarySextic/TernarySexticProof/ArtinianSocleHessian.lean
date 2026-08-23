import TernarySextic.TernarySexticProof.HessianNullExactSyzygy
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Jacobson.Artinian

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Socle-supported Hessian-null classes

This file isolates the elementary local-algebra part of the nonreduced
component argument.  If `sigma` lies both in an ideal `I` and in the
annihilator of `I`, then `sigma^2 = 0`.  Hence every coefficient vector of
the form `sigma * c` has zero coordinate sum of squares.  At a symmetric
SOCP, `HessianNullExactSyzygy` says that a nonzero exact cubic-syzygy class
cannot have this property.

The results below deliberately assume that the socle-supported vector has
already been lifted to the honest polynomial syzygy class.  Constructing
that lift is the regularity/range-fiber part of blueprint Lemma 3.2. -/

/-- An element in an ideal which annihilates that ideal has square zero. -/
theorem sq_eq_zero_of_mem_ideal_annihilator
    {R : Type*} [CommRing R] (I : Ideal R) (sigma : R)
    (hsigmaI : sigma ∈ I) (hsigmaSocle : sigma ∈ I.annihilator) :
    sigma ^ 2 = 0 := by
  have hmul : sigma * sigma = 0 :=
    Submodule.mem_annihilator.mp hsigmaSocle sigma hsigmaI
  simpa [pow_two] using hmul

/-- Multiply every coordinate of a vector by the same ring element. -/
def leftMulVector
    {R : Type*} [CommRing R] {n : Type*}
    (sigma : R) (c : n → R) : n → R :=
  fun i ↦ sigma * c i

/-- Pulling a common factor out of all coordinates pulls its square out of
the coordinate-square sum. -/
theorem coefficientSumSq_leftMulVector
    {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (sigma : R) (c : n → R) :
    coefficientSumSq (leftMulVector sigma c) =
      sigma ^ 2 * coefficientSumSq c := by
  classical
  simp only [coefficientSumSq, leftMulVector]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- A vector supported by a square-zero scalar is isotropic for the
coordinate-square form. -/
theorem coefficientSumSq_leftMulVector_eq_zero_of_sq_eq_zero
    {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    {sigma : R} (hsigma : sigma ^ 2 = 0) (c : n → R) :
    coefficientSumSq (leftMulVector sigma c) = 0 := by
  rw [coefficientSumSq_leftMulVector, hsigma, zero_mul]

/-- A common scalar multiple is nonzero if one coefficient is a unit and
the scalar is nonzero. -/
theorem leftMulVector_ne_zero_of_isUnit_coordinate
    {R : Type*} [CommRing R] {n : Type*}
    {sigma : R} (hsigma : sigma ≠ 0) (c : n → R)
    (i : n) (hci : IsUnit (c i)) :
    leftMulVector sigma c ≠ 0 := by
  intro hzero
  have hi : sigma * c i = 0 := by
    simpa [leftMulVector] using congrFun hzero i
  have hi' : c i * sigma = 0 := by simpa [mul_comm] using hi
  exact hsigma (hci.mul_right_eq_zero.mp hi')

/-- At a symmetric SOCP, an honest cubic-syzygy class with a common
square-zero factor must vanish. -/
theorem squareZero_leftMulVector_eq_zero_of_mem_flatCubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (sigma : FlatOperatorAlgebra hflat) (hsigmaSq : sigma ^ 2 = 0)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : leftMulVector sigma c ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    leftMulVector sigma c = 0 := by
  by_contra hne
  have hsumNe :=
    coefficientSumSq_ne_zero_of_nonzero_flatCubicSyzygyClass
      hB hu hsocp ell hflat (leftMulVector sigma c) hc hne
  exact hsumNe
    (coefficientSumSq_leftMulVector_eq_zero_of_sq_eq_zero hsigmaSq c)

/-- If one coefficient is a unit, the preceding vanishing forces the
square-zero common factor itself to vanish. -/
theorem squareZero_eq_zero_of_unitCoordinate_mem_universal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (sigma : FlatOperatorAlgebra hflat) (hsigmaSq : sigma ^ 2 = 0)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (i : Fin 5) (hci : IsUnit (c i))
    (hc : leftMulVector sigma c ∈
      universalFlatCubicSyzygySubmodule hflat u hu) :
    sigma = 0 := by
  by_contra hsigma
  apply leftMulVector_ne_zero_of_isUnit_coordinate hsigma c i hci
  apply squareZero_leftMulVector_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat sigma hsigmaSq c
  simpa only [one_mul] using hc (1 : FlatOperatorAlgebra hflat)

/-- At a symmetric SOCP, an honest cubic-syzygy class supported by an
ideal-socle element must be the zero class. -/
theorem idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (I : Ideal (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaI : sigma ∈ I) (hsigmaSocle : sigma ∈ I.annihilator)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : leftMulVector sigma c ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    leftMulVector sigma c = 0 := by
  apply squareZero_leftMulVector_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat sigma
      (sq_eq_zero_of_mem_ideal_annihilator I sigma hsigmaI hsigmaSocle)
      c hc

/-- In particular, an ideal-socle element is zero once a socle-supported
honest syzygy class has a unit coefficient. -/
theorem idealSocle_eq_zero_of_unitCoordinate_flatCubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (I : Ideal (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaI : sigma ∈ I) (hsigmaSocle : sigma ∈ I.annihilator)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (i : Fin 5) (hci : IsUnit (c i))
    (hc : leftMulVector sigma c ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    sigma = 0 := by
  by_contra hsigma
  exact leftMulVector_ne_zero_of_isUnit_coordinate hsigma c i hci
    (idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
      hB hu hsocp ell hflat I sigma hsigmaI hsigmaSocle c hc)

/-- Universal membership is stronger than honest class membership, so the
same socle obstruction applies directly to a universal socle multiple. -/
theorem idealSocle_eq_zero_of_unitCoordinate_mem_universal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (I : Ideal (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaI : sigma ∈ I) (hsigmaSocle : sigma ∈ I.annihilator)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (i : Fin 5) (hci : IsUnit (c i))
    (hc : leftMulVector sigma c ∈
      universalFlatCubicSyzygySubmodule hflat u hu) :
    sigma = 0 := by
  apply idealSocle_eq_zero_of_unitCoordinate_flatCubicSyzygyClass
    hB hu hsocp ell hflat I sigma hsigmaI hsigmaSocle c i hci
  simpa only [one_mul] using hc (1 : FlatOperatorAlgebra hflat)

/-! ## The last nonzero maximal-ideal power

In an Artinian local ring, a nonzero maximal ideal has a nonzero element in
its socle: take an element in the last nonzero power of the maximal ideal.
This is the elementary Artinian substitute for the scheme-theoretic sentence
"a nonreduced local component has a nonzero socle element in its maximal
ideal". -/

/-- A nonzero nilpotent ideal contains a nonzero element which lies in the
ideal and annihilates it.  Applied to the maximal ideal of an Artinian local
ring, this is the usual existence of a nonzero maximal-ideal socle element. -/
theorem exists_nonzero_idealSocle_of_isNilpotent
    {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I ≠ ⊥) (hnil : IsNilpotent I) :
    ∃ sigma : R, sigma ≠ 0 ∧ sigma ∈ I ∧ sigma ∈ I.annihilator := by
  let n : ℕ := Nat.find hnil
  have hn : I ^ n = ⊥ := Nat.find_spec hnil
  have hnZero : n ≠ 0 := by
    intro hn0
    have hpow : I ^ 0 = ⊥ := by simpa [hn0] using hn
    have htop : (⊤ : Ideal R) = ⊥ := by simpa using hpow
    apply hI
    apply le_antisymm
    · rw [← htop]
      exact le_top
    · exact bot_le
  obtain ⟨k, hkDef⟩ := Nat.exists_eq_succ_of_ne_zero hnZero
  have hkZero : k ≠ 0 := by
    intro hk0
    subst k
    have hIZero : I = ⊥ := by simpa [hkDef] using hn
    exact hI hIZero
  have hkNe : I ^ k ≠ ⊥ := by
    intro hk
    have hlt : k < n := by omega
    exact (Nat.find_min hnil hlt) hk
  obtain ⟨sigma, hsigmaPow, hsigmaNe⟩ :=
    (I ^ k).ne_bot_iff.mp hkNe
  refine ⟨sigma, hsigmaNe, Ideal.pow_le_self hkZero hsigmaPow, ?_⟩
  apply Submodule.mem_annihilator.mpr
  intro r hr
  have hprod : sigma * r ∈ I ^ (k + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hsigmaPow hr
  have hkn : k + 1 = n := hkDef.symm
  rw [hkn, hn] at hprod
  exact (Submodule.mem_bot R).mp hprod

/-- Specialization to the maximal ideal of an Artinian local ring. -/
theorem exists_nonzero_maximalIdealSocle
    (R : Type*) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (hm : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ∃ sigma : R, sigma ≠ 0 ∧
      sigma ∈ IsLocalRing.maximalIdeal R ∧
      sigma ∈ (IsLocalRing.maximalIdeal R).annihilator := by
  apply exists_nonzero_idealSocle_of_isNilpotent
    (IsLocalRing.maximalIdeal R) hm
  exact (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance

/-- An Artinian local ring is a field if every maximal-ideal socle element
vanishes. -/
theorem isField_of_maximalIdealSocle_eq_zero
    (R : Type*) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (hsocle : ∀ sigma : R,
      sigma ∈ IsLocalRing.maximalIdeal R →
      sigma ∈ (IsLocalRing.maximalIdeal R).annihilator →
      sigma = 0) :
    IsField R := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  by_contra hm
  obtain ⟨sigma, hsigmaNe, hsigmaM, hsigmaSocle⟩ :=
    exists_nonzero_maximalIdealSocle R hm
  exact hsigmaNe (hsocle sigma hsigmaM hsigmaSocle)

/-- Component-reduced consequence in the exact form used by blueprint
Lemma 3.2.  If every nonzero socle element of a nilpotent ideal produces a
nonzero honest exact syzygy class, then the ideal is zero.  No universal
stability and no globally invertible coefficient are needed. -/
theorem flatOperator_nilpotentIdeal_eq_bot_of_socleExactLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (I : Ideal (FlatOperatorAlgebra hflat))
    (hInil : IsNilpotent I)
    (hlift : ∀ sigma : FlatOperatorAlgebra hflat,
      sigma ≠ 0 →
      sigma ∈ I → sigma ∈ I.annihilator →
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
        leftMulVector sigma c ≠ 0 ∧
          leftMulVector sigma c ∈
            flatCubicSyzygyClassSpace hflat u hu) :
    I = ⊥ := by
  by_contra hI
  obtain ⟨sigma, hsigmaNe, hsigmaM, hsigmaSocle⟩ :=
    exists_nonzero_idealSocle_of_isNilpotent I hI hInil
  obtain ⟨c, hcNe, hc⟩ :=
    hlift sigma hsigmaNe hsigmaM hsigmaSocle
  exact hcNe
    (idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
      hB hu hsocp ell hflat I sigma hsigmaM hsigmaSocle c hc)

/-- A convenient stronger corollary: universal socle multiples with one
globally invertible coefficient supply the nonzero honest lifts required by
`flatOperator_nilpotentIdeal_eq_bot_of_socleExactLifts`. -/
theorem flatOperator_nilpotentIdeal_eq_bot_of_socleUniversalLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (I : Ideal (FlatOperatorAlgebra hflat))
    (hInil : IsNilpotent I)
    (hlift : ∀ sigma : FlatOperatorAlgebra hflat,
      sigma ≠ 0 →
      sigma ∈ I → sigma ∈ I.annihilator →
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat, ∃ i : Fin 5,
        IsUnit (c i) ∧
          leftMulVector sigma c ∈
            universalFlatCubicSyzygySubmodule hflat u hu) :
    I = ⊥ := by
  apply flatOperator_nilpotentIdeal_eq_bot_of_socleExactLifts
    hB hu hsocp ell hflat I hInil
  intro sigma hsigmaNe hsigmaI hsigmaSocle
  obtain ⟨c, i, hci, hc⟩ :=
    hlift sigma hsigmaNe hsigmaI hsigmaSocle
  refine ⟨c,
    leftMulVector_ne_zero_of_isUnit_coordinate hsigmaNe c i hci, ?_⟩
  simpa only [one_mul] using hc (1 : FlatOperatorAlgebra hflat)

end TernarySextic
