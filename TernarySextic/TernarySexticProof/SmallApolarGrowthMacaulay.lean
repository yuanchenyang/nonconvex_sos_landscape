import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowProduct
import TernarySextic.TernarySexticProof.SmallApolarGrowthTwo

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Convert cubic shadow counts into Hilbert-function inequalities for a
ternary sextic apolar algebra. -/

/-- Cubic apolar relations remain apolar after multiplication by every
linear form. -/
theorem submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
    (lambda : ApolarFunctional) :
    submoduleProduct (leftApolarKernel lambda 3 3)
        (⊤ : Submodule ℝ (Form 1)) ≤
      leftApolarKernel lambda 4 2 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact formMul_mem_leftApolarKernel
    (x.1 : Form 3) (x.2 : Form 1) x.1.2

/-- Rank-nullity in middle degree. -/
theorem finrank_cubicApolarKernel_add_hilbertValue
    (lambda : ApolarFunctional) :
    Module.finrank ℝ (leftApolarKernel lambda 3 3) +
      apolarHilbertValue lambda 3 3 = 10 := by
  have h := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  rw [finrank_form_three] at h
  change apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) = 10 at h
  omega

/-- Rank-nullity in degree four, using Gorenstein symmetry to identify the
quotient dimension with the degree-two Hilbert value. -/
theorem finrank_quarticApolarKernel_add_hilbertValue_two
    (lambda : ApolarFunctional) :
    Module.finrank ℝ (leftApolarKernel lambda 4 2) +
      apolarHilbertValue lambda 2 4 = 15 := by
  have hsymm : apolarHilbertValue lambda 4 2 =
      apolarHilbertValue lambda 2 4 := by
    exact apolarHilbertValue_comm lambda 4 2
  have h := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
  rw [finrank_form_four] at h
  change apolarHilbertValue lambda 4 2 +
      Module.finrank ℝ (leftApolarKernel lambda 4 2) = 15 at h
  rw [hsymm] at h
  omega

theorem apolarHilbertValue_two_four_le_one_of_three_three_eq_one
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 1) :
    apolarHilbertValue lambda 2 4 ≤ 1 := by
  have hK3 : Module.finrank ℝ
      (leftApolarKernel lambda 3 3) = 9 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hprod :=
    finrank_submoduleProduct_cubic_linears_ge_fourteen_of_finrank_nine
      (leftApolarKernel lambda 3 3) hK3
  have hprodLe := Submodule.finrank_mono
    (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
      lambda)
  have hK4lower : 14 ≤ Module.finrank ℝ
      (leftApolarKernel lambda 4 2) := hprod.trans hprodLe
  have hK4 := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

theorem apolarHilbertValue_two_four_le_two_of_three_three_eq_two
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    apolarHilbertValue lambda 2 4 ≤ 2 := by
  have hK3 : Module.finrank ℝ
      (leftApolarKernel lambda 3 3) = 8 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hprod :=
    finrank_submoduleProduct_cubic_linears_ge_thirteen_of_finrank_eight
      (leftApolarKernel lambda 3 3) hK3
  have hprodLe := Submodule.finrank_mono
    (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
      lambda)
  have hK4lower : 13 ≤ Module.finrank ℝ
      (leftApolarKernel lambda 4 2) := hprod.trans hprodLe
  have hK4 := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

/-- The rank-three middle value forces flatness on its left, without a
separate monotonicity hypothesis. -/
theorem apolarHilbertValue_two_four_le_three_of_three_three_eq_three
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    apolarHilbertValue lambda 2 4 ≤ 3 := by
  have hK3 : Module.finrank ℝ
      (leftApolarKernel lambda 3 3) = 7 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hprod :=
    finrank_submoduleProduct_cubic_linears_ge_twelve_of_finrank_seven
      (leftApolarKernel lambda 3 3) hK3
  have hprodLe := Submodule.finrank_mono
    (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
      lambda)
  have hK4lower : 12 ≤ Module.finrank ℝ
      (leftApolarKernel lambda 4 2) := hprod.trans hprodLe
  have hK4 := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

/-- The generic six-pivot shadow count leaves only the exceptional `(5,4)`
descent when the middle value is four. -/
theorem apolarHilbertValue_two_four_le_five_of_three_three_eq_four
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 4) :
    apolarHilbertValue lambda 2 4 ≤ 5 := by
  have hK3 : Module.finrank ℝ
      (leftApolarKernel lambda 3 3) = 6 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hprod :=
    finrank_submoduleProduct_cubic_linears_ge_ten_of_finrank_six
      (leftApolarKernel lambda 3 3) hK3
  have hprodLe := Submodule.finrank_mono
    (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
      lambda)
  have hK4lower : 10 ≤ Module.finrank ℝ
      (leftApolarKernel lambda 4 2) := hprod.trans hprodLe
  have hK4 := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

/-- Essential dimension three and middle rank three force the flat `(3,3)`
pair outright. -/
theorem apolarHilbertValue_two_four_eq_three_of_one_five_eq_three_of_three_three_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    apolarHilbertValue lambda 2 4 = 3 := by
  have hlow :=
    three_le_apolarHilbertValue_two_four_of_one_five_eq_three lambda h1
  have hupp :=
    apolarHilbertValue_two_four_le_three_of_three_three_eq_three lambda h3
  omega

end TernarySextic
