import TernarySextic.TernarySexticProof.HomogeneousHilbertBurchDescent

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

private theorem primitive_cross_of_nonzero_constant_mul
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

/-- Primitive Hilbert--Burch descent when the generator and minor vectors
may have mixed degrees, but their zeroth entries are nonzero homogeneous
polynomials of the same degree.  This is the graded `(2,3,3)` situation. -/
theorem homogeneousHilbertBurch_descent_of_primitive_at_zero
    {q u v : Fin 3 → HomogeneousPolynomial}
    (hqPrimitive : IsPrimitiveVector q)
    {degree : ℕ}
    (hq₀Homogeneous : (q 0).IsHomogeneous degree)
    (hm₀Homogeneous : (koszulCross3 u v 0).IsHomogeneous degree)
    (hq₀Ne : q 0 ≠ 0)
    (hm₀Ne : koszulCross3 u v 0 ≠ 0)
    (hu : koszulDot3 q u = 0) (hv : koszulDot3 q v = 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ i : Fin 3,
        q i = MvPolynomial.C c * koszulCross3 u v i) ∧
      HilbertBurchSyzygyExact q ![u, v] ∧
      Function.Injective (hilbertBurchColumnCombination ![u, v]) := by
  have hqNe : q ≠ 0 := by
    intro hz
    exact hq₀Ne (congrFun hz 0)
  have hmNe : koszulCross3 u v ≠ 0 := by
    intro hz
    exact hm₀Ne (congrFun hz 0)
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
    rw [show vectorToFraction
      (0 : Fin 3 → HomogeneousPolynomial) = 0 by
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
    apply hm₀Ne
    simpa [hrZero] using (hrCross 0).symm
  have hqDegree : (q 0).totalDegree = degree :=
    hq₀Homogeneous.totalDegree hq₀Ne
  have hmDegree : (koszulCross3 u v 0).totalDegree = degree :=
    hm₀Homogeneous.totalDegree hm₀Ne
  have hrDegree : r.totalDegree = 0 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hrNe hq₀Ne
    rw [hrCross 0, hqDegree, hmDegree] at hmul
    omega
  let a : ℝ := MvPolynomial.coeff 0 r
  have hra : r = MvPolynomial.C a :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrDegree
  have haNe : a ≠ 0 := by
    intro haZero
    apply hrNe
    rw [hra, haZero]
    simp
  let c := a⁻¹
  have hcNe : c ≠ 0 := inv_ne_zero haNe
  have hqCross : ∀ i : Fin 3,
      q i = MvPolynomial.C c * koszulCross3 u v i := by
    intro i
    rw [← hrCross i, hra]
    dsimp only [c]
    rw [← mul_assoc, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ haNe]
    simp
  have hmPrimitive : IsPrimitiveVector (koszulCross3 u v) :=
    primitive_cross_of_nonzero_constant_mul hqPrimitive hqCross
  have hmExact : HilbertBurchSyzygyExact
      (koszulCross3 u v) ![u, v] :=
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
