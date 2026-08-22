import TernarySextic.TernarySexticProof.BinaryFlatFiniteIdealDimensions

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace TernarySextic

/-! # The nonreal codimension-two maximal ideal is not square-zero -/

/-- A one-dimensional maximal ideal with a two-dimensional real residue
field is not square-zero. -/
theorem maximalIdeal_sq_ne_bot_of_finrank_one_two
    {A : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A]
    (m : MaximalSpectrum A)
    (hIdeal : Module.finrank ℝ
      (m.asIdeal.restrictScalars ℝ) = 1)
    (hResidue : Module.finrank ℝ (A ⧸ m.asIdeal) = 2) :
    m.asIdeal * m.asIdeal ≠ ⊥ := by
  letI : Field (A ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra.IsAlgebraic ℝ (A ⧸ m.asIdeal) :=
    Algebra.IsAlgebraic.of_finite ℝ (A ⧸ m.asIdeal)
  obtain ⟨x, hx, hspan⟩ :=
    exists_nonzero_span_singleton_of_finrank_eq_one
      (m.asIdeal.restrictScalars ℝ) hIdeal
  have hxm : x ∈ m.asIdeal := by
    change x ∈ m.asIdeal.restrictScalars ℝ
    rw [hspan]
    exact Submodule.mem_span_singleton_self x
  rcases Real.nonempty_algEquiv_or (A ⧸ m.asIdeal) with
      hreal | hcomplex
  · obtain ⟨phi⟩ := hreal
    have hdim := LinearEquiv.finrank_eq phi.toLinearEquiv
    rw [hResidue] at hdim
    norm_num at hdim
  · obtain ⟨phi⟩ := hcomplex
    let theta : A ⧸ m.asIdeal := phi.symm Complex.I
    have htheta : theta * theta = -1 := by
      apply phi.injective
      simp only [map_mul, map_neg, map_one, theta,
        AlgEquiv.apply_symm_apply, Complex.I_mul_I]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective theta
    have hrsq : r * r + 1 ∈ m.asIdeal := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Ideal.Quotient.mk m.asIdeal (r * r + 1) = 0
      rw [map_add, map_mul, hr, htheta, map_one]
      exact neg_add_cancel 1
    intro hsqBot
    have hrxMem : r * x ∈ m.asIdeal.restrictScalars ℝ := by
      exact m.asIdeal.mul_mem_left r hxm
    rw [hspan] at hrxMem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hrxMem
    have hrx : r * x = a • x := ha.symm
    have hr2x : (r * r) * x = (a * a) • x := by
      calc
        (r * r) * x = r * (r * x) := by rw [mul_assoc]
        _ = r * (a • x) := by rw [hrx]
        _ = a • (r * x) := Algebra.mul_smul_comm a r x
        _ = a • (a • x) := by rw [hrx]
        _ = (a * a) • x := by rw [mul_smul]
    have hproductZero : (r * r + 1) * x = 0 := by
      have hmem : (r * r + 1) * x ∈
          m.asIdeal * m.asIdeal :=
        Ideal.mul_mem_mul hrsq hxm
      rw [hsqBot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have hscalarZero : (a * a + 1) • x = 0 := by
      calc
        (a * a + 1) • x = (a * a) • x + (1 : ℝ) • x := by
          rw [add_smul]
        _ = (r * r) * x + x := by rw [one_smul, hr2x]
        _ = (r * r + 1) * x := by rw [add_mul, one_mul]
        _ = 0 := hproductZero
    have haPos : 0 < a * a + 1 := by nlinarith [sq_nonneg a]
    rcases smul_eq_zero.mp hscalarZero with haZero | hxZero
    · exact (ne_of_gt haPos) haZero
    · exact hx hxZero

end TernarySextic
