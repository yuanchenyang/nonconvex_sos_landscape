import TernarySextic.TernarySexticProof.HilbertBurchSaturationCore
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

theorem exists_pair_linear_combination_of_cross_dot_eq_zero
    {K : Type*} [Field K]
    {u v a : Fin 3 → K}
    (hq : koszulCross3 u v ≠ 0)
    (ha : koszulDot3 (koszulCross3 u v) a = 0) :
    ∃ r t : K, a = fun i ↦ r * u i + t * v i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
  fin_cases k
  · let d := koszulCross3 u v 0
    have hd : d ≠ 0 := by simpa [d] using hk
    let r := (a 1 * v 2 - a 2 * v 1) / d
    let t := (u 1 * a 2 - u 2 * a 1) / d
    refine ⟨r, t, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [koszulDot3, koszulCross3] at ha
      dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      linear_combination ha
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
  · let d := koszulCross3 u v 1
    have hd : d ≠ 0 := by simpa [d] using hk
    let r := (a 2 * v 0 - a 0 * v 2) / d
    let t := (u 2 * a 0 - u 0 * a 2) / d
    refine ⟨r, t, funext fun i ↦ ?_⟩
    fin_cases i
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
    · simp [koszulDot3, koszulCross3] at ha
      dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      linear_combination ha
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
  · let d := koszulCross3 u v 2
    have hd : d ≠ 0 := by simpa [d] using hk
    let r := (a 0 * v 1 - a 1 * v 0) / d
    let t := (u 0 * a 1 - u 1 * a 0) / d
    refine ⟨r, t, funext fun i ↦ ?_⟩
    fin_cases i
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
    · dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      ring
    · simp [koszulDot3, koszulCross3] at ha
      dsimp only [r, t]
      field_simp [hd]
      simp [d, koszulCross3]
      linear_combination ha

section FractionDescent

variable {R : Type*} [CommRing R] [IsDomain R]

def IsPrimitiveVector (q : Fin 3 → R) : Prop :=
  ∀ d : R, (∀ i : Fin 3, d ∣ q i) → IsUnit d

def vectorToFraction (a : Fin 3 → R) :
    Fin 3 → FractionRing R :=
  fun i ↦ algebraMap R (FractionRing R) (a i)

omit [IsDomain R] in
theorem vectorToFraction_injective :
    Function.Injective (vectorToFraction (R := R)) := by
  intro a b hab
  funext i
  exact (IsFractionRing.injective R (FractionRing R))
    (congrFun hab i)

omit [IsDomain R] in
theorem vectorToFraction_cross (u v : Fin 3 → R) :
    vectorToFraction (koszulCross3 u v) =
      koszulCross3 (vectorToFraction u) (vectorToFraction v) := by
  funext i
  fin_cases i <;>
    simp [vectorToFraction, koszulCross3]

omit [IsDomain R] in
theorem vectorToFraction_dot (u v : Fin 3 → R) :
    algebraMap R (FractionRing R) (koszulDot3 u v) =
      koszulDot3 (vectorToFraction u) (vectorToFraction v) := by
  simp [vectorToFraction, koszulDot3]

theorem hilbertBurchColumnCombination_injective_of_cross_ne_zero
    {u v : Fin 3 → R} (hq : koszulCross3 u v ≠ 0) :
    Function.Injective (hilbertBurchColumnCombination ![u, v]) := by
  intro a b hab
  have hi : ∀ i : Fin 3,
      u i * a 0 + v i * a 1 = u i * b 0 + v i * b 1 := by
    intro i
    have := congrFun hab i
    simpa [hilbertBurchColumnCombination] using this
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
  have h₀ : a 0 = b 0 := by
    apply sub_eq_zero.mp
    have hmul : koszulCross3 u v k * (a 0 - b 0) = 0 := by
      fin_cases k
      · change (u 1 * v 2 - u 2 * v 1) * (a 0 - b 0) = 0
        linear_combination v 2 * hi 1 - v 1 * hi 2
      · change (u 2 * v 0 - u 0 * v 2) * (a 0 - b 0) = 0
        linear_combination v 0 * hi 2 - v 2 * hi 0
      · change (u 0 * v 1 - u 1 * v 0) * (a 0 - b 0) = 0
        linear_combination v 1 * hi 0 - v 0 * hi 1
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have h₁ : a 1 = b 1 := by
    apply sub_eq_zero.mp
    have hmul : koszulCross3 u v k * (a 1 - b 1) = 0 := by
      fin_cases k
      · change (u 1 * v 2 - u 2 * v 1) * (a 1 - b 1) = 0
        linear_combination u 1 * hi 2 - u 2 * hi 1
      · change (u 2 * v 0 - u 0 * v 2) * (a 1 - b 1) = 0
        linear_combination u 2 * hi 0 - u 0 * hi 2
      · change (u 0 * v 1 - u 1 * v 0) * (a 1 - b 1) = 0
        linear_combination u 0 * hi 1 - u 1 * hi 0
    exact (mul_eq_zero.mp hmul).resolve_left hk
  funext j
  fin_cases j
  · exact h₀
  · exact h₁

variable [UniqueFactorizationMonoid R]

private theorem fraction_mul_integral_cross_mul
    {rho : FractionRing R} {q b : R}
    (h : rho * algebraMap R (FractionRing R) q =
      algebraMap R (FractionRing R) b) :
    IsFractionRing.num R rho * q =
      (IsFractionRing.den R rho : R) * b := by
  have hnum : rho * algebraMap R (FractionRing R)
      (IsFractionRing.den R rho) =
      algebraMap R (FractionRing R) (IsFractionRing.num R rho) :=
    (IsFractionRing.num_mul_den_eq_num_iff_eq'
      (A := R) (x := rho) (y := rho)).mpr rfl
  apply IsFractionRing.injective R (FractionRing R)
  simp only [map_mul]
  rw [← hnum]
  calc
    (rho * algebraMap R (FractionRing R)
        (IsFractionRing.den R rho)) *
        algebraMap R (FractionRing R) q =
        algebraMap R (FractionRing R)
          (IsFractionRing.den R rho) *
          (rho * algebraMap R (FractionRing R) q) := by ring
    _ = _ := by rw [h]

theorem fraction_isInteger_of_mul_primitive_vector
    {rho : FractionRing R} {q b : Fin 3 → R}
    (hprimitive : IsPrimitiveVector q)
    (h : ∀ i : Fin 3,
      rho * algebraMap R (FractionRing R) (q i) =
        algebraMap R (FractionRing R) (b i)) :
    IsLocalization.IsInteger R rho := by
  have hdenUnit : IsUnit (IsFractionRing.den R rho : R) := by
    apply hprimitive
    intro i
    have hcross := fraction_mul_integral_cross_mul (h i)
    have hdvd : (IsFractionRing.den R rho : R) ∣
        IsFractionRing.num R rho * q i := by
      exact ⟨b i, hcross⟩
    exact (IsFractionRing.num_den_reduced R rho).symm.dvd_of_dvd_mul_left hdvd
  exact IsFractionRing.isInteger_of_isUnit_den hdenUnit

theorem hilbertBurchSyzygyExact_of_primitive_cross
    {u v : Fin 3 → R}
    (hq : koszulCross3 u v ≠ 0)
    (hprimitive : IsPrimitiveVector (koszulCross3 u v)) :
    HilbertBurchSyzygyExact (koszulCross3 u v) ![u, v] := by
  intro a ha
  let uK := vectorToFraction u
  let vK := vectorToFraction v
  let aK := vectorToFraction a
  have hqK : koszulCross3 uK vK ≠ 0 := by
    intro hz
    apply hq
    apply vectorToFraction_injective
    rw [vectorToFraction_cross]
    rw [show vectorToFraction (0 : Fin 3 → R) = 0 by
      funext i
      simp [vectorToFraction]]
    simpa [uK, vK] using hz
  have haK : koszulDot3 (koszulCross3 uK vK) aK = 0 := by
    have hmap := congrArg (algebraMap R (FractionRing R)) ha
    rw [map_zero, vectorToFraction_dot] at hmap
    rw [vectorToFraction_cross] at hmap
    exact hmap
  obtain ⟨rho, tau, hcomb⟩ :=
    exists_pair_linear_combination_of_cross_dot_eq_zero hqK haK
  let brho : Fin 3 → R := koszulCross3 a v
  have hrho : ∀ i : Fin 3,
      rho * algebraMap R (FractionRing R) (koszulCross3 u v i) =
        algebraMap R (FractionRing R) (brho i) := by
    intro i
    fin_cases i
    · have h1 := congrFun hcomb 1
      have h2 := congrFun hcomb 2
      simp [aK, uK, vK, vectorToFraction, brho, koszulCross3] at h1 h2 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (v 2)) * h1 +
          algebraMap R (FractionRing R) (v 1) * h2
    · have h0 := congrFun hcomb 0
      have h2 := congrFun hcomb 2
      simp [aK, uK, vK, vectorToFraction, brho, koszulCross3] at h0 h2 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (v 0)) * h2 +
          algebraMap R (FractionRing R) (v 2) * h0
    · have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp [aK, uK, vK, vectorToFraction, brho, koszulCross3] at h0 h1 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (v 1)) * h0 +
          algebraMap R (FractionRing R) (v 0) * h1
  have hrhoInteger : IsLocalization.IsInteger R rho :=
    fraction_isInteger_of_mul_primitive_vector hprimitive hrho
  let btau : Fin 3 → R := koszulCross3 u a
  have htau : ∀ i : Fin 3,
      tau * algebraMap R (FractionRing R) (koszulCross3 u v i) =
        algebraMap R (FractionRing R) (btau i) := by
    intro i
    fin_cases i
    · have h1 := congrFun hcomb 1
      have h2 := congrFun hcomb 2
      simp [aK, uK, vK, vectorToFraction, btau, koszulCross3] at h1 h2 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (u 1)) * h2 +
          algebraMap R (FractionRing R) (u 2) * h1
    · have h0 := congrFun hcomb 0
      have h2 := congrFun hcomb 2
      simp [aK, uK, vK, vectorToFraction, btau, koszulCross3] at h0 h2 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (u 2)) * h0 +
          algebraMap R (FractionRing R) (u 0) * h2
    · have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp [aK, uK, vK, vectorToFraction, btau, koszulCross3] at h0 h1 ⊢
      linear_combination
        -(algebraMap R (FractionRing R) (u 0)) * h1 +
          algebraMap R (FractionRing R) (u 1) * h0
  have htauInteger : IsLocalization.IsInteger R tau :=
    fraction_isInteger_of_mul_primitive_vector hprimitive htau
  obtain ⟨r, hr⟩ := hrhoInteger
  obtain ⟨t, ht⟩ := htauInteger
  refine ⟨![r, t], ?_⟩
  funext i
  apply IsFractionRing.injective R (FractionRing R)
  have hi := congrFun hcomb i
  simp [hilbertBurchColumnCombination, aK, uK, vK,
    vectorToFraction, ← hr, ← ht] at hi ⊢
  simpa [mul_comm] using hi.symm

end FractionDescent

end TernarySextic
