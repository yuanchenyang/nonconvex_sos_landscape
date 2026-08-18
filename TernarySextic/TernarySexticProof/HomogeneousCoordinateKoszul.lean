import TernarySextic.TernarySexticProof.KoszulSaturationCore
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

abbrev HomogeneousPolynomial := MvPolynomial (Fin 3) ℝ

/-- The three homogeneous coordinate variables. -/
def homCoordinate (i : Fin 3) : HomogeneousPolynomial :=
  MvPolynomial.X i

private theorem homCoordinate_ne_zero (i : Fin 3) :
    homCoordinate i ≠ 0 := by
  exact MvPolynomial.X_ne_zero i

private theorem homCoordinate_pair_isRelPrime
    {i j : Fin 3} (hij : i ≠ j) :
    IsRelPrime (homCoordinate i) (homCoordinate j) := by
  apply (MvPolynomial.X_prime (R := ℝ) (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr
  simpa [homCoordinate] using hij

private noncomputable def divideByCoordinate
    (i : Fin 3) (p : HomogeneousPolynomial) : HomogeneousPolynomial :=
  MvPolynomial.divMonomial p (Finsupp.single i 1)

private noncomputable def remainderByCoordinate
    (i : Fin 3) (p : HomogeneousPolynomial) : HomogeneousPolynomial :=
  MvPolynomial.modMonomial p (Finsupp.single i 1)

private theorem coordinate_divide_add_remainder
    (i : Fin 3) (p : HomogeneousPolynomial) :
    homCoordinate i * divideByCoordinate i p + remainderByCoordinate i p = p := by
  exact MvPolynomial.divMonomial_add_modMonomial_single p i

private theorem remainder_support_coordinate_eq_zero
    (i : Fin 3) (p : HomogeneousPolynomial) :
    ∀ n ∈ (remainderByCoordinate i p).support, n i = 0 := by
  let d := divideByCoordinate i p
  let r := remainderByCoordinate i p
  have hdecomp : homCoordinate i * d + r = p :=
    coordinate_divide_add_remainder i p
  have hdvd : homCoordinate i ∣ p - r := by
    refine ⟨d, ?_⟩
    linear_combination -hdecomp
  exact (MvPolynomial.eq_modMonomial_single_iff hdvd).mp rfl

private theorem coordinate_mul_remainder_support_coordinate_eq_zero
    {i j : Fin 3} (hij : i ≠ j) (p : HomogeneousPolynomial) :
    ∀ n ∈ (homCoordinate j * remainderByCoordinate i p).support,
      n i = 0 := by
  intro n hn
  rw [homCoordinate, MvPolynomial.support_X_mul] at hn
  obtain ⟨m, hm, hmn⟩ := Finset.mem_map.mp hn
  rw [← hmn]
  simp [hij, remainder_support_coordinate_eq_zero i p m hm]

private theorem sum_coordinate_mul_remainders_support_coordinate_eq_zero
    (p q : HomogeneousPolynomial) :
    ∀ n ∈
      (homCoordinate 1 * remainderByCoordinate 0 p +
        homCoordinate 2 * remainderByCoordinate 0 q).support,
      n 0 = 0 := by
  intro n hn
  have hn' := MvPolynomial.support_add hn
  rw [Finset.mem_union] at hn'
  rcases hn' with hn' | hn'
  · exact coordinate_mul_remainder_support_coordinate_eq_zero
      (by decide : (0 : Fin 3) ≠ 1) p n hn'
  · exact coordinate_mul_remainder_support_coordinate_eq_zero
      (by decide : (0 : Fin 3) ≠ 2) q n hn'

private theorem coordinate_zero_remainder_relation
    {a : Fin 3 → HomogeneousPolynomial}
    (ha : koszulDot3 homCoordinate a = 0) :
    homCoordinate 1 * remainderByCoordinate 0 (a 1) +
        homCoordinate 2 * remainderByCoordinate 0 (a 2) = 0 := by
  let d₁ := divideByCoordinate 0 (a 1)
  let d₂ := divideByCoordinate 0 (a 2)
  let r₁ := remainderByCoordinate 0 (a 1)
  let r₂ := remainderByCoordinate 0 (a 2)
  have hdecomp₁ : homCoordinate 0 * d₁ + r₁ = a 1 :=
    coordinate_divide_add_remainder 0 (a 1)
  have hdecomp₂ : homCoordinate 0 * d₂ + r₂ = a 2 :=
    coordinate_divide_add_remainder 0 (a 2)
  let t := homCoordinate 1 * r₁ + homCoordinate 2 * r₂
  have htDvd : homCoordinate 0 ∣ t := by
    refine ⟨-(a 0 + homCoordinate 1 * d₁ + homCoordinate 2 * d₂), ?_⟩
    simp only [koszulDot3] at ha
    dsimp only [t]
    linear_combination ha + homCoordinate 1 * hdecomp₁ +
      homCoordinate 2 * hdecomp₂
  have htSupport : ∀ n ∈ t.support, n 0 = 0 := by
    exact sum_coordinate_mul_remainders_support_coordinate_eq_zero
      (a 1) (a 2)
  have htSelfMod :
      t = MvPolynomial.modMonomial t (Finsupp.single (0 : Fin 3) 1) := by
    apply (MvPolynomial.eq_modMonomial_single_iff (p := t) (r := t) ?_).mpr
    · exact htSupport
    · simp
  have htModZero :
      MvPolynomial.modMonomial t (Finsupp.single (0 : Fin 3) 1) = 0 :=
    MvPolynomial.X_dvd_iff_modMonomial_eq_zero.mp htDvd
  change t = 0
  exact htSelfMod.trans htModZero

private theorem homCoordinate_dot_exact :
    ∀ a : Fin 3 → HomogeneousPolynomial,
      koszulDot3 homCoordinate a = 0 →
        ∃ b : Fin 3 → HomogeneousPolynomial,
          a = koszulCross3 homCoordinate b := by
  intro a ha
  let d₁ := divideByCoordinate 0 (a 1)
  let d₂ := divideByCoordinate 0 (a 2)
  let r₁ := remainderByCoordinate 0 (a 1)
  let r₂ := remainderByCoordinate 0 (a 2)
  have hr : homCoordinate 1 * r₁ + homCoordinate 2 * r₂ = 0 :=
    coordinate_zero_remainder_relation ha
  obtain ⟨c, hr₁, hr₂⟩ := relPrime_pair_syzygy
    (homCoordinate_ne_zero 2)
    (homCoordinate_pair_isRelPrime (by decide : (1 : Fin 3) ≠ 2)) hr
  have hdecomp₁ : homCoordinate 0 * d₁ + r₁ = a 1 :=
    coordinate_divide_add_remainder 0 (a 1)
  have hdecomp₂ : homCoordinate 0 * d₂ + r₂ = a 2 :=
    coordinate_divide_add_remainder 0 (a 2)
  have hzero :
      homCoordinate 0 *
        (a 0 + homCoordinate 1 * d₁ + homCoordinate 2 * d₂) = 0 := by
    simp only [koszulDot3] at ha
    linear_combination ha + homCoordinate 1 * hdecomp₁ +
      homCoordinate 2 * hdecomp₂ -
      homCoordinate 1 * hr₁ - homCoordinate 2 * hr₂
  have hfirst :
      a 0 = -(homCoordinate 1 * d₁ + homCoordinate 2 * d₂) := by
    have hz := (mul_eq_zero.mp hzero).resolve_left (homCoordinate_ne_zero 0)
    linear_combination hz
  refine ⟨![c, d₂, -d₁], funext fun i ↦ ?_⟩
  fin_cases i
  · simp [koszulCross3]
    linear_combination hfirst
  · simp [koszulCross3]
    linear_combination -hdecomp₁ + hr₁
  · simp [koszulCross3]
    linear_combination -hdecomp₂ + hr₂

private theorem homCoordinate_cross_exact :
    ∀ a : Fin 3 → HomogeneousPolynomial,
      koszulCross3 homCoordinate a = 0 →
        ∃ r : HomogeneousPolynomial,
          a = fun i ↦ r * homCoordinate i := by
  intro a ha
  have h₁ := congrFun ha 1
  have h₂ := congrFun ha 2
  simp [koszulCross3] at h₁ h₂
  have hxDvd : homCoordinate 0 ∣ a 0 := by
    have hprod : homCoordinate 0 ∣ homCoordinate 2 * a 0 := by
      refine ⟨a 2, ?_⟩
      linear_combination h₁
    rcases MvPolynomial.X_dvd_mul_iff.mp hprod with hbad | hgood
    · have hindex : (0 : Fin 3) = 2 := by
        exact MvPolynomial.X_dvd_X.mp hbad
      omega
    · exact hgood
  obtain ⟨r, hr⟩ := hxDvd
  refine ⟨r, funext fun i ↦ ?_⟩
  fin_cases i
  · simpa [mul_comm] using hr
  · apply mul_left_cancel₀ (homCoordinate_ne_zero 0)
    change homCoordinate 0 * a 1 =
      homCoordinate 0 * (r * homCoordinate 1)
    calc
      homCoordinate 0 * a 1 = homCoordinate 1 * a 0 := sub_eq_zero.mp h₂
      _ = homCoordinate 0 * (r * homCoordinate 1) := by rw [hr]; ring
  · apply mul_left_cancel₀ (homCoordinate_ne_zero 0)
    change homCoordinate 0 * a 2 =
      homCoordinate 0 * (r * homCoordinate 2)
    calc
      homCoordinate 0 * a 2 = homCoordinate 2 * a 0 := (sub_eq_zero.mp h₁).symm
      _ = homCoordinate 0 * (r * homCoordinate 2) := by rw [hr]; ring

/-- Exactness of the Koszul complex on the three homogeneous coordinates. -/
theorem homCoordinate_koszulExact :
    ThreeCoordinateKoszulExact homCoordinate where
  dot_eq_zero := homCoordinate_dot_exact
  cross_eq_zero := homCoordinate_cross_exact

end TernarySextic
