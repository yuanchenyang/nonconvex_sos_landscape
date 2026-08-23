import TernarySextic.TernarySexticProof.ArtinianSocleHessian

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Socle localization of residue-field relations

This is the local algebra step in blueprint Lemma 3.2.  If a relation is
zero only modulo an ideal, multiplying it by an element of the ideal's
annihilator makes it an exact relation.  At a maximal ideal, a coefficient
which is nonzero in the residue field remains nonzero after multiplication
by a nonzero socle element.
-/

/-- A vector whose image is coordinatewise in `I` becomes an exact kernel
vector after multiplication by an element annihilating `I`. -/
theorem smul_mem_ker_of_map_values_mem_ideal_annihilator
    {R : Type*} [CommRing R] {n q : ℕ}
    (T : (Fin n → R) →ₗ[R] (Fin q → R))
    (I : Ideal R) (sigma : R) (hsigma : sigma ∈ I.annihilator)
    (c : Fin n → R) (hc : ∀ j : Fin q, T c j ∈ I) :
    sigma • c ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_smul]
  funext j
  exact Submodule.mem_annihilator.mp hsigma (T c j) (hc j)

/-- A nonzero socle element cannot be killed by an element which is nonzero
in the corresponding residue field. -/
theorem mul_ne_zero_of_mem_maximalIdeal_annihilator_and_quotient_ne_zero
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (sigma c : R)
    (hsigma : sigma ≠ 0) (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hc : Ideal.Quotient.mk m.asIdeal c ≠ 0) :
    sigma * c ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro hsc
  obtain ⟨r, hr⟩ :=
    Ideal.Quotient.mk_surjective
      ((Ideal.Quotient.mk m.asIdeal c)⁻¹)
  have hrc : r * c - 1 ∈ m.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub, map_mul, hr, inv_mul_cancel₀ hc, map_one, sub_self]
  have hsDiff : sigma * (r * c - 1) = 0 :=
    Submodule.mem_annihilator.mp hsigmaSocle (r * c - 1) hrc
  have hsProd : sigma * (r * c) = 0 := by
    calc
      sigma * (r * c) = r * (sigma * c) := by ring
      _ = 0 := by rw [hsc, mul_zero]
  apply hsigma
  calc
    sigma = sigma * (r * c) - sigma * (r * c - 1) := by ring
    _ = 0 := by rw [hsProd, hsDiff, sub_self]

/-- Coordinatewise version: a residue-visible vector remains nonzero after
multiplication by a nonzero element of the maximal-ideal socle. -/
theorem leftMulVector_ne_zero_of_maximalResidue_ne_zero
    {R : Type*} [CommRing R] {n : ℕ}
    (m : MaximalSpectrum R) (sigma : R)
    (hsigma : sigma ≠ 0) (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (c : Fin n → R)
    (hc : (fun i ↦ Ideal.Quotient.mk m.asIdeal (c i)) ≠ 0) :
    leftMulVector sigma c ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n,
      Ideal.Quotient.mk m.asIdeal (c i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hc
    funext i
    exact h i
  intro hzero
  have hcoord : sigma * c i = 0 := by
    simpa [leftMulVector] using congrFun hzero i
  exact
    (mul_ne_zero_of_mem_maximalIdeal_annihilator_and_quotient_ne_zero
      m sigma (c i) hsigma hsigmaSocle hi) hcoord

end TernarySextic
