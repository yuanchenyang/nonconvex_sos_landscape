import TernarySextic.TernarySexticProof.HilbertBurchSyzygyDescent
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurch33
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

private theorem exists_scalar_of_cross_eq_zero
    {K : Type*} [Field K] {m q : Fin 3 → K}
    (hm : m ≠ 0) (hcross : koszulCross3 m q = 0) :
    ∃ t : K, q = fun i ↦ t * m i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
  fin_cases k
  · let t := q 0 / m 0
    have hm₀ : m 0 ≠ 0 := hk
    refine ⟨t, funext fun i ↦ ?_⟩
    have h₁ := congrFun hcross 1
    have h₂ := congrFun hcross 2
    fin_cases i
    · change q 0 = t * m 0
      dsimp only [t]
      field_simp [hm₀]
    · change q 1 = t * m 1
      simp [koszulCross3] at h₂
      dsimp only [t]
      field_simp [hm₀]
      linear_combination h₂
    · change q 2 = t * m 2
      simp [koszulCross3] at h₁
      dsimp only [t]
      field_simp [hm₀]
      linear_combination -h₁
  · let t := q 1 / m 1
    have hm₁ : m 1 ≠ 0 := hk
    refine ⟨t, funext fun i ↦ ?_⟩
    have h₀ := congrFun hcross 0
    have h₂ := congrFun hcross 2
    fin_cases i
    · change q 0 = t * m 0
      simp [koszulCross3] at h₂
      dsimp only [t]
      field_simp [hm₁]
      linear_combination -h₂
    · change q 1 = t * m 1
      dsimp only [t]
      field_simp [hm₁]
    · change q 2 = t * m 2
      simp [koszulCross3] at h₀
      dsimp only [t]
      field_simp [hm₁]
      linear_combination h₀
  · let t := q 2 / m 2
    have hm₂ : m 2 ≠ 0 := hk
    refine ⟨t, funext fun i ↦ ?_⟩
    have h₀ := congrFun hcross 0
    have h₁ := congrFun hcross 1
    fin_cases i
    · change q 0 = t * m 0
      simp [koszulCross3] at h₁
      dsimp only [t]
      field_simp [hm₂]
      linear_combination h₁
    · change q 1 = t * m 1
      simp [koszulCross3] at h₀
      dsimp only [t]
      field_simp [hm₂]
      linear_combination -h₀
    · change q 2 = t * m 2
      dsimp only [t]
      field_simp [hm₂]

/-- Over a field, a nonzero vector perpendicular to two independent
columns is a scalar multiple of their cross product. -/
theorem exists_scalar_mul_cross_of_two_dot_eq_zero
    {K : Type*} [Field K] {q u v : Fin 3 → K}
    (hm : koszulCross3 u v ≠ 0)
    (hu : koszulDot3 q u = 0) (hv : koszulDot3 q v = 0) :
    ∃ t : K, q = fun i ↦ t * koszulCross3 u v i := by
  let m := koszulCross3 u v
  have hcross : koszulCross3 m q = 0 := by
    funext i
    simp [koszulDot3] at hu hv
    fin_cases i
    · simp [m, koszulCross3]
      linear_combination v 0 * hu - u 0 * hv
    · simp [m, koszulCross3]
      linear_combination v 1 * hu - u 1 * hv
    · simp [m, koszulCross3]
      linear_combination v 2 * hu - u 2 * hv
  exact exists_scalar_of_cross_eq_zero hm hcross

private theorem cross_isHomogeneous_two
    {u v : Fin 3 → HomogeneousPolynomial}
    (hu : ∀ i : Fin 3, (u i).IsHomogeneous 1)
    (hv : ∀ i : Fin 3, (v i).IsHomogeneous 1)
    (i : Fin 3) :
    (koszulCross3 u v i).IsHomogeneous 2 := by
  fin_cases i <;>
    simp only [koszulCross3] <;>
    exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

private theorem primitive_of_nonzero_constant_mul
    {q m : Fin 3 → HomogeneousPolynomial} {c : ℝ}
    (hq : IsPrimitiveVector q)
    (hqm : ∀ i : Fin 3, q i = MvPolynomial.C c * m i) :
    IsPrimitiveVector m := by
  intro d hd
  apply hq
  intro i
  obtain ⟨a, ha⟩ := hd i
  refine ⟨MvPolynomial.C c * a, ?_⟩
  rw [hqm i, ha]
  ring

/-- Primitive homogeneous quadratic descent.  The two linear columns have
nonzero cross product `m`; if the primitive quadratic vector `q` is
annihilated by both columns, then `q` is a nonzero real scalar multiple of
`m`.  Consequently the columns give the complete first syzygy module of
`q`. -/
theorem homogeneousHilbertBurch_descent_of_primitive
    {q u v : Fin 3 → HomogeneousPolynomial}
    (hqPrimitive : IsPrimitiveVector q)
    (hqHomogeneous : ∀ i : Fin 3, (q i).IsHomogeneous 2)
    (huHomogeneous : ∀ i : Fin 3, (u i).IsHomogeneous 1)
    (hvHomogeneous : ∀ i : Fin 3, (v i).IsHomogeneous 1)
    (hqNe : q ≠ 0)
    (hmNe : koszulCross3 u v ≠ 0)
    (hu : koszulDot3 q u = 0) (hv : koszulDot3 q v = 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ i : Fin 3,
        q i = MvPolynomial.C c * koszulCross3 u v i) ∧
      HilbertBurchSyzygyExact q ![u, v] ∧
      Function.Injective (hilbertBurchColumnCombination ![u, v]) := by
  let qK := vectorToFraction q
  let uK := vectorToFraction u
  let vK := vectorToFraction v
  have hmKNe : koszulCross3 uK vK ≠ 0 := by
    intro hz
    apply hmNe
    apply vectorToFraction_injective
    rw [vectorToFraction_cross]
    rw [show vectorToFraction
      (0 : Fin 3 → HomogeneousPolynomial) = 0 by
        funext i
        simp [vectorToFraction]]
    simpa [uK, vK] using hz
  have huK : koszulDot3 qK uK = 0 := by
    have h := congrArg
      (algebraMap HomogeneousPolynomial
        (FractionRing HomogeneousPolynomial)) hu
    rw [map_zero, vectorToFraction_dot] at h
    exact h
  have hvK : koszulDot3 qK vK = 0 := by
    have h := congrArg
      (algebraMap HomogeneousPolynomial
        (FractionRing HomogeneousPolynomial)) hv
    rw [map_zero, vectorToFraction_dot] at h
    exact h
  obtain ⟨t, ht⟩ :=
    exists_scalar_mul_cross_of_two_dot_eq_zero hmKNe huK hvK
  rw [← vectorToFraction_cross u v] at ht
  dsimp only [qK] at ht
  have htNe : t ≠ 0 := by
    intro htZero
    apply hqNe
    apply vectorToFraction_injective
    rw [show vectorToFraction (0 : Fin 3 → HomogeneousPolynomial) = 0 by
      funext i
      simp [vectorToFraction]]
    simpa [qK, htZero] using ht
  let rho : FractionRing HomogeneousPolynomial := t⁻¹
  have hrho : ∀ i : Fin 3,
      rho * algebraMap HomogeneousPolynomial
          (FractionRing HomogeneousPolynomial) (q i) =
        algebraMap HomogeneousPolynomial
          (FractionRing HomogeneousPolynomial) (koszulCross3 u v i) := by
    intro i
    have hi := congrFun ht i
    have hi' : algebraMap HomogeneousPolynomial
        (FractionRing HomogeneousPolynomial) (q i) =
      t * algebraMap HomogeneousPolynomial
        (FractionRing HomogeneousPolynomial) (koszulCross3 u v i) := by
      simpa [vectorToFraction] using hi
    dsimp only [rho]
    rw [hi']
    field_simp [htNe]
  have hrhoInteger : IsLocalization.IsInteger HomogeneousPolynomial rho :=
    fraction_isInteger_of_mul_primitive_vector hqPrimitive hrho
  obtain ⟨r, hr⟩ := hrhoInteger
  have hrCross : ∀ i : Fin 3,
      r * q i = koszulCross3 u v i := by
    intro i
    apply IsFractionRing.injective HomogeneousPolynomial
      (FractionRing HomogeneousPolynomial)
    rw [map_mul, hr]
    exact hrho i
  have hrNe : r ≠ 0 := by
    intro hrZero
    apply hmNe
    funext i
    simpa [hrZero] using (hrCross i).symm
  obtain ⟨i, hqi⟩ := Function.ne_iff.mp hqNe
  have hmi : koszulCross3 u v i ≠ 0 := by
    rw [← hrCross i]
    exact mul_ne_zero hrNe hqi
  have hqDegree : (q i).totalDegree = 2 :=
    (hqHomogeneous i).totalDegree hqi
  have hmDegree : (koszulCross3 u v i).totalDegree = 2 :=
    (cross_isHomogeneous_two huHomogeneous hvHomogeneous i).totalDegree hmi
  have hrDegree : r.totalDegree = 0 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hrNe hqi
    rw [hrCross i, hqDegree, hmDegree] at hmul
    omega
  let a : ℝ := MvPolynomial.coeff 0 r
  have hra : r = MvPolynomial.C a := by
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrDegree
  have haNe : a ≠ 0 := by
    intro haZero
    apply hrNe
    rw [hra, haZero]
    simp
  let c := a⁻¹
  have hcNe : c ≠ 0 := inv_ne_zero haNe
  have hqCross : ∀ i : Fin 3,
      q i = MvPolynomial.C c * koszulCross3 u v i := by
    intro j
    rw [← hrCross j, hra]
    dsimp only [c]
    rw [← mul_assoc, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ haNe]
    simp
  have hmPrimitive : IsPrimitiveVector (koszulCross3 u v) :=
    primitive_of_nonzero_constant_mul hqPrimitive hqCross
  have hmExact :
      HilbertBurchSyzygyExact (koszulCross3 u v) ![u, v] :=
    hilbertBurchSyzygyExact_of_primitive_cross hmNe hmPrimitive
  have hqExact : HilbertBurchSyzygyExact q ![u, v] := by
    intro z hz
    have hmz : koszulDot3 (koszulCross3 u v) z = 0 := by
      have hscaled : MvPolynomial.C c *
          koszulDot3 (koszulCross3 u v) z = 0 := by
        simpa [koszulDot3, hqCross, mul_add, mul_assoc] using hz
      exact (mul_eq_zero.mp hscaled).resolve_left
        (by simpa using hcNe)
    exact hmExact z hmz
  exact ⟨c, hcNe, hqCross, hqExact,
    hilbertBurchColumnCombination_injective_of_cross_ne_zero hmNe⟩

end TernarySextic
