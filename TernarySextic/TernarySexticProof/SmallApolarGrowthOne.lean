import TernarySextic.TernarySexticProof.ApolarSymmetry
import TernarySextic.TernarySexticProof.ProductSpaces

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! The codimension-one Macaulay step and its first consequence for the
small ternary apolar Hilbert function. -/

private theorem apolarHilbertValue_eq_finrank_quotient_growthOne
    (lambda : ApolarFunctional) (a b : ℕ) :
    apolarHilbertValue lambda a b =
      Module.finrank ℝ (Form a ⧸ leftApolarKernel lambda a b) := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda a b)
  have hquotient :=
    (leftApolarKernel lambda a b).finrank_quotient_add_finrank
  change apolarHilbertValue lambda a b +
      Module.finrank ℝ (leftApolarKernel lambda a b) =
      Module.finrank ℝ (Form a) at hrankNullity
  omega

/-- A hyperplane in one tagged degree generates a subspace of codimension
at most one in the next degree.  This is the first nontrivial Macaulay
growth step.  The proof uses only commutativity: choose a product outside
the hyperplane, reduce every factor modulo that product, and commute the
two linear factors. -/
theorem finrank_quotient_submoduleProduct_hyperplane_linears_le_one
    {n : ℕ} (H : Submodule ℝ (Form (n + 1)))
    (hH : Module.finrank ℝ (Form (n + 1) ⧸ H) = 1) :
    Module.finrank ℝ
        (Form ((n + 1) + 1) ⧸
          submoduleProduct H (⊤ : Submodule ℝ (Form 1))) ≤ 1 := by
  have hex : ∃ p : Form n, ∃ ell : Form 1,
      formMul p ell ∉ H := by
    by_contra hnone
    have hall (p : Form n) (ell : Form 1) : formMul p ell ∈ H := by
      by_contra hmem
      exact hnone ⟨p, ell, hmem⟩
    have hprodLe : submoduleProduct
        (⊤ : Submodule ℝ (Form n))
        (⊤ : Submodule ℝ (Form 1)) ≤ H := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact hall (x.1 : Form n) (x.2 : Form 1)
    have htopLe : (⊤ : Submodule ℝ (Form (n + 1))) ≤ H := by
      rw [← submoduleProduct_top_eq_top n 1]
      exact hprodLe
    have hHtop : H = ⊤ := top_unique htopLe
    rw [hHtop] at hH
    simp at hH
  obtain ⟨p, ell₀, hf₀⟩ := hex
  let f₀ : Form (n + 1) := formMul p ell₀
  have hf₀' : f₀ ∉ H := by simpa [f₀] using hf₀
  have hHcover : H ⊔ ℝ ∙ f₀ = ⊤ :=
    (Submodule.sup_span_singleton_eq_top_iff hf₀').mpr hH
  have decompose (f : Form (n + 1)) :
      ∃ h : Form (n + 1), h ∈ H ∧
        ∃ c : ℝ, f = h + c • f₀ := by
    have hf : f ∈ H ⊔ ℝ ∙ f₀ := by
      rw [hHcover]
      trivial
    obtain ⟨h, hh, z, hz, hhz⟩ := Submodule.mem_sup.mp hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨h, hh, c, ?_⟩
    rw [← hc] at hhz
    exact hhz.symm
  let P : Submodule ℝ (Form ((n + 1) + 1)) :=
    submoduleProduct H (⊤ : Submodule ℝ (Form 1))
  let g₀ : Form ((n + 1) + 1) := formMul f₀ ell₀
  have hf₀mul (ell : Form 1) :
      formMul f₀ ell ∈ P ⊔ ℝ ∙ g₀ := by
    obtain ⟨h, hh, c, heq⟩ := decompose (formMul p ell)
    have hmulEq : formMul f₀ ell =
        formMul h ell₀ + c • g₀ := by
      calc
        formMul f₀ ell = formMul (formMul p ell) ell₀ := by
          apply Subtype.ext
          simp [f₀, formMul]
          ring
        _ = formMul (h + c • f₀) ell₀ := by rw [heq]
        _ = formMul h ell₀ + c • g₀ := by
          simp [g₀, formMul_add_left, formMul_smul_left]
    rw [hmulEq]
    exact (P ⊔ ℝ ∙ g₀).add_mem
      (Submodule.mem_sup_left
        (formMul_mem_submoduleProduct hh (by simp)))
      (Submodule.mem_sup_right
        (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self g₀)))
  have hPcover : P ⊔ ℝ ∙ g₀ = ⊤ := by
    apply top_unique
    rw [← submoduleProduct_top_eq_top (n + 1) 1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨h, hh, c, heq⟩ := decompose (x.1 : Form (n + 1))
    have hmulEq : formMul (x.1 : Form (n + 1)) (x.2 : Form 1) =
        formMul h (x.2 : Form 1) +
          c • formMul f₀ (x.2 : Form 1) := by
      rw [heq, formMul_add_left, formMul_smul_left]
    change formMul (x.1 : Form (n + 1)) (x.2 : Form 1) ∈
      P ⊔ ℝ ∙ g₀
    rw [hmulEq]
    exact (P ⊔ ℝ ∙ g₀).add_mem
      (Submodule.mem_sup_left
        (formMul_mem_submoduleProduct hh (by simp)))
      ((P ⊔ ℝ ∙ g₀).smul_mem c
        (hf₀mul (x.2 : Form 1)))
  by_cases hg₀ : g₀ ∈ P
  · have hPtop : P = ⊤ := by
      apply top_unique
      rw [← hPcover]
      exact sup_le le_rfl
        ((Submodule.span_singleton_le_iff_mem g₀ P).mpr hg₀)
    rw [show submoduleProduct H
        (⊤ : Submodule ℝ (Form 1)) = P by rfl, hPtop]
    simp
  · have hquot : Module.finrank ℝ
        (Form ((n + 1) + 1) ⧸ P) = 1 :=
      (Submodule.sup_span_singleton_eq_top_iff hg₀).mp hPcover
    simpa [P] using hquot.le

/-- Essential dimension three rules out degree-two apolar Hilbert value
zero. -/
theorem apolarHilbertValue_two_four_ne_zero_of_one_five_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    apolarHilbertValue lambda 2 4 ≠ 0 := by
  intro h2
  have h4 : apolarHilbertValue lambda 4 2 = 0 := by
    rw [apolarHilbertValue_comm]
    exact h2
  let K₄ := leftApolarKernel lambda 4 2
  have hK₄top : K₄ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrankNullity :=
      (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 4 2 +
        Module.finrank ℝ K₄ = Module.finrank ℝ (Form 4)
      at hrankNullity
    rw [h4, zero_add] at hrankNullity
    exact hrankNullity
  have hK₅top : leftApolarKernel lambda 5 1 = ⊤ := by
    apply top_unique
    intro f _hf
    rw [← submoduleProduct_top_eq_top 4 1] at _hf
    induction _hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨x, rfl⟩ := hf
        have hxK : (x.1 : Form 4) ∈ K₄ := by
          rw [hK₄top]
          trivial
        exact formMul_mem_leftApolarKernel
          (x.1 : Form 4) (x.2 : Form 1) (by simpa [K₄] using hxK)
    | zero => exact (leftApolarKernel lambda 5 1).zero_mem
    | add f g _hf _hg hfmem hgmem =>
        exact (leftApolarKernel lambda 5 1).add_mem hfmem hgmem
    | smul r f _hf hfmem =>
        exact (leftApolarKernel lambda 5 1).smul_mem r hfmem
  have h5 : apolarHilbertValue lambda 5 1 = 0 := by
    rw [apolarHilbertValue_eq_finrank_quotient_growthOne, hK₅top]
    simp
  have h5' : apolarHilbertValue lambda 5 1 = 3 := by
    rw [apolarHilbertValue_comm]
    exact h1
  omega

/-- Essential dimension three also rules out degree-two Hilbert value one.
The codimension-one degree-four kernel would have growth at most one in
degree five, contradicting apolar symmetry. -/
theorem apolarHilbertValue_two_four_ne_one_of_one_five_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    apolarHilbertValue lambda 2 4 ≠ 1 := by
  intro h2
  have h4 : apolarHilbertValue lambda 4 2 = 1 := by
    rw [apolarHilbertValue_comm]
    exact h2
  let K₄ := leftApolarKernel lambda 4 2
  let P := submoduleProduct K₄ (⊤ : Submodule ℝ (Form 1))
  let K₅ := leftApolarKernel lambda 5 1
  have hK₄quot : Module.finrank ℝ (Form 4 ⧸ K₄) = 1 := by
    rw [← apolarHilbertValue_eq_finrank_quotient_growthOne]
    exact h4
  have hPquot : Module.finrank ℝ (Form 5 ⧸ P) ≤ 1 := by
    simpa [P, K₄] using
      (finrank_quotient_submoduleProduct_hyperplane_linears_le_one
        (n := 3) K₄ hK₄quot)
  have hPK : P ≤ K₅ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact formMul_mem_leftApolarKernel
      (x.1 : Form 4) (x.2 : Form 1) x.1.2
  let piQ : (Form 5 ⧸ P) →ₗ[ℝ] (Form 5 ⧸ K₅) :=
    P.mapQ K₅ LinearMap.id (by
      intro f hf
      exact hPK hf)
  have hpiQSurj : Function.Surjective piQ := by
    intro qbar
    refine Submodule.Quotient.induction_on K₅ qbar ?_
    intro f
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    simp [piQ, Submodule.mapQ_apply]
  have hK₅quot : Module.finrank ℝ (Form 5 ⧸ K₅) ≤ 1 := by
    have hrange : LinearMap.range piQ = ⊤ :=
      LinearMap.range_eq_top.mpr hpiQSurj
    have hdim := LinearMap.finrank_range_le piQ
    rw [hrange] at hdim
    have hdim' : Module.finrank ℝ (Form 5 ⧸ K₅) ≤
        Module.finrank ℝ (Form 5 ⧸ P) := by
      simpa using hdim
    exact hdim'.trans hPquot
  have h5le : apolarHilbertValue lambda 5 1 ≤ 1 := by
    rw [apolarHilbertValue_eq_finrank_quotient_growthOne]
    exact hK₅quot
  have h5 : apolarHilbertValue lambda 5 1 = 3 := by
    rw [apolarHilbertValue_comm]
    exact h1
  omega

/-- The codimension-zero and codimension-one growth steps give the first
part of the degree-two lower bound in essential dimension three. -/
theorem two_le_apolarHilbertValue_two_four_of_one_five_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    2 ≤ apolarHilbertValue lambda 2 4 := by
  have hne₀ :=
    apolarHilbertValue_two_four_ne_zero_of_one_five_eq_three lambda h1
  have hne₁ :=
    apolarHilbertValue_two_four_ne_one_of_one_five_eq_three lambda h1
  omega

end TernarySextic
