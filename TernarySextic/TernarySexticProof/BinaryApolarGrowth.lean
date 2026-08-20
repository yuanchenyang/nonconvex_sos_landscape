import TernarySextic.TernarySexticProof.ApolarRankStratification
import TernarySextic.TernarySexticProof.BinaryProductDimensions

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Binary apolar growth at middle ranks two and three. -/

/-- Quartics in the chosen essential linear variables. -/
def essentialQuartics (lambda : ApolarFunctional) :
    Submodule ℝ (Form 4) :=
  binaryQuartics (essentialLinearSpace lambda)

/-- Binary quartics annihilated by the sextic functional. -/
def binaryQuarticApolarKernel (lambda : ApolarFunctional) :
    Submodule ℝ (Form 4) :=
  essentialQuartics lambda ⊓ leftApolarKernel lambda 4 2

private theorem linearKernel_mul_cubics_le_quarticKernel
    (lambda : ApolarFunctional) :
    submoduleProduct (leftApolarKernel lambda 1 5)
      (⊤ : Submodule ℝ (Form 3)) ≤ leftApolarKernel lambda 4 2 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xf, rfl⟩
  exact formMul_mem_leftApolarKernel (xf.1 : Form 1)
    (xf.2 : Form 3) xf.1.2

private theorem linears_mul_cubicKernel_le_quarticKernel
    (lambda : ApolarFunctional) :
    submoduleProduct (⊤ : Submodule ℝ (Form 1))
      (leftApolarKernel lambda 3 3) ≤ leftApolarKernel lambda 4 2 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xf, rfl⟩
  exact formMul_mem_leftApolarKernel_of_right (xf.1 : Form 1)
    (xf.2 : Form 3) xf.2.2

/-- Every quartic is congruent modulo the degree-four apolar kernel to a
quartic in the essential linear variables. -/
theorem apolarKernel_sup_essentialQuartics (lambda : ApolarFunctional) :
    leftApolarKernel lambda 4 2 ⊔ essentialQuartics lambda = ⊤ := by
  let E := leftApolarKernel lambda 1 5
  let W := essentialLinearSpace lambda
  let K := leftApolarKernel lambda 3 3
  let G := essentialCubics lambda
  let J := leftApolarKernel lambda 4 2
  let H := essentialQuartics lambda
  let U := J ⊔ H
  have hEW : E ⊔ W = ⊤ :=
    apolarKernel_sup_essentialLinearSpace lambda
  have hKG : K ⊔ G = ⊤ :=
    apolarKernel_sup_essentialCubics lambda
  have hEK : submoduleProduct E K ≤ U :=
    (submoduleProduct_mono le_rfl le_top).trans
      ((linearKernel_mul_cubics_le_quarticKernel lambda).trans le_sup_left)
  have hEG : submoduleProduct E G ≤ U :=
    (submoduleProduct_mono le_rfl le_top).trans
      ((linearKernel_mul_cubics_le_quarticKernel lambda).trans le_sup_left)
  have hWK : submoduleProduct W K ≤ U :=
    (submoduleProduct_mono le_top le_rfl).trans
      ((linears_mul_cubicKernel_le_quarticKernel lambda).trans le_sup_left)
  have hWG : submoduleProduct W G ≤ U := by
    change essentialQuartics lambda ≤ U
    exact le_sup_right
  have htopLe : (⊤ : Submodule ℝ (Form 4)) ≤ U := by
    rw [← submoduleProduct_top_eq_top 1 3, ← hEW, ← hKG]
    simp only [submoduleProduct_sup_left, submoduleProduct_sup_right]
    exact sup_le (sup_le hEK hWK) (sup_le hEG hWG)
  exact top_unique htopLe

/-- Exact rank-nullity inside the essential binary quartic space. -/
theorem hilbert_four_add_finrank_binaryQuarticApolarKernel
    (lambda : ApolarFunctional) :
    apolarHilbertValue lambda 4 2 +
      Module.finrank ℝ (binaryQuarticApolarKernel lambda) =
      Module.finrank ℝ (essentialQuartics lambda) := by
  have hsup : leftApolarKernel lambda 4 2 ⊔
      essentialQuartics lambda = ⊤ :=
    apolarKernel_sup_essentialQuartics lambda
  have hdimSupInf := Submodule.finrank_sup_add_finrank_inf_eq
    (leftApolarKernel lambda 4 2) (essentialQuartics lambda)
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 4 2)
  change apolarHilbertValue lambda 4 2 +
      Module.finrank ℝ (leftApolarKernel lambda 4 2) =
      Module.finrank ℝ (Form 4) at hrankNullity
  rw [hsup] at hdimSupInf
  have hdimSupInf' : Module.finrank ℝ (Form 4) +
      Module.finrank ℝ
        (leftApolarKernel lambda 4 2 ⊓ essentialQuartics lambda :
          Submodule ℝ (Form 4)) =
      Module.finrank ℝ (leftApolarKernel lambda 4 2) +
        Module.finrank ℝ (essentialQuartics lambda) := by
    simpa using hdimSupInf
  have hinter : leftApolarKernel lambda 4 2 ⊓ essentialQuartics lambda =
      binaryQuarticApolarKernel lambda := by
    rw [inf_comm]
    rfl
  rw [hinter] at hdimSupInf'
  omega

/-- Products of binary cubic apolar relations and essential linear forms
remain binary quartic apolar relations. -/
theorem submoduleProduct_binaryCubicKernel_essential_le_quarticKernel
    (lambda : ApolarFunctional) :
    submoduleProduct (binaryCubicApolarKernel lambda)
      (essentialLinearSpace lambda) ≤ binaryQuarticApolarKernel lambda := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨fx, rfl⟩
  constructor
  · have htarget := formMul_mem_binaryQuartics fx.2.2 fx.1.2.1
    change formMul (fx.1 : Form 3) (fx.2 : Form 1) ∈
      essentialQuartics lambda
    have heq : formMul (fx.1 : Form 3) (fx.2 : Form 1) =
        formMul (fx.2 : Form 1) (fx.1 : Form 3) := by
      apply Subtype.ext
      exact formMul_comm (fx.1 : Form 3) (fx.2 : Form 1)
    rw [heq]
    exact htarget
  · exact formMul_mem_leftApolarKernel (fx.1 : Form 3)
      (fx.2 : Form 1) fx.1.2.2

theorem finrank_essentialQuadrics_eq_three_of_hilbert_one_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (essentialQuadrics lambda) = 3 := by
  apply finrank_binaryQuadrics_eq_three_of_finrank_eq_two
  rw [finrank_essentialLinearSpace, h1]

theorem finrank_essentialCubics_eq_four_of_hilbert_one_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (essentialCubics lambda) = 4 := by
  apply finrank_binaryCubics_eq_four_of_finrank_eq_two
  rw [finrank_essentialLinearSpace, h1]

theorem finrank_essentialQuartics_eq_five_of_hilbert_one_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (essentialQuartics lambda) = 5 := by
  apply finrank_binaryQuartics_eq_five_of_finrank_eq_two
  rw [finrank_essentialLinearSpace, h1]

/-- A binary sextic with middle Hilbert value two has flat pair `(2,2)`. -/
theorem binary_flat_hilbert_pair_22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    apolarHilbertValue lambda 2 4 = 2 ∧
      apolarHilbertValue lambda 3 3 = 2 := by
  let W := essentialLinearSpace lambda
  let Q₂ := binaryQuadraticApolarKernel lambda
  let Q₃ := binaryCubicApolarKernel lambda
  let Q₄ := binaryQuarticApolarKernel lambda
  have hW : Module.finrank ℝ W = 2 := by
    calc
      Module.finrank ℝ W = apolarHilbertValue lambda 1 5 := by
        simpa [W] using finrank_essentialLinearSpace lambda
      _ = 2 := h1
  have hE₂ : Module.finrank ℝ (essentialQuadrics lambda) = 3 :=
    finrank_essentialQuadrics_eq_three_of_hilbert_one_eq_two lambda h1
  have hE₃ : Module.finrank ℝ (essentialCubics lambda) = 4 :=
    finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1
  have hE₄ : Module.finrank ℝ (essentialQuartics lambda) = 5 :=
    finrank_essentialQuartics_eq_five_of_hilbert_one_eq_two lambda h1
  have hQ₃ : Module.finrank ℝ Q₃ = 2 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3, hE₃] at hdim
    simpa [Q₃] using (show Module.finrank ℝ
      (binaryCubicApolarKernel lambda) = 2 by omega)
  have h2lower : 2 ≤ apolarHilbertValue lambda 2 4 := by
    by_contra hnot
    have hQ₂lower : 2 ≤ Module.finrank ℝ Q₂ := by
      have hdim := hilbert_two_add_finrank_binaryQuadraticApolarKernel lambda
      rw [hE₂] at hdim
      simpa [Q₂] using (show 2 ≤ Module.finrank ℝ
        (binaryQuadraticApolarKernel lambda) by omega)
    have hprod : 3 ≤ Module.finrank ℝ
        (submoduleProduct Q₂ W) :=
      finrank_submoduleProduct_forms_linears_ge_three W Q₂ hW hQ₂lower
    have hle : submoduleProduct Q₂ W ≤ Q₃ := by
      simpa [Q₂, Q₃, W] using
        submoduleProduct_binaryQuadraticKernel_essential_le_cubicKernel lambda
    have hdimLe := Submodule.finrank_mono hle
    rw [hQ₃] at hdimLe
    omega
  have hQ₃le : Q₃ ≤ binaryCubics W := by
    intro f hf
    change f ∈ essentialCubics lambda
    exact hf.1
  have hprod3 : 3 ≤ Module.finrank ℝ
      (submoduleProduct Q₃ W) :=
    finrank_submoduleProduct_binaryCubics_ge_three W Q₃ hW hQ₃ hQ₃le
  have hprodLe : submoduleProduct Q₃ W ≤ Q₄ := by
    simpa [Q₃, Q₄, W] using
      submoduleProduct_binaryCubicKernel_essential_le_quarticKernel lambda
  have hQ₄lower : 3 ≤ Module.finrank ℝ Q₄ :=
    hprod3.trans (Submodule.finrank_mono hprodLe)
  have h4rel := hilbert_four_add_finrank_binaryQuarticApolarKernel lambda
  rw [hE₄] at h4rel
  have hsym := apolarHilbertValue_comm lambda 4 2
  have h2upper : apolarHilbertValue lambda 2 4 ≤ 2 := by
    change 3 ≤ Module.finrank ℝ
      (binaryQuarticApolarKernel lambda) at hQ₄lower
    omega
  exact ⟨by omega, h3⟩

/-- A binary sextic with middle Hilbert value three has flat pair `(3,3)`. -/
theorem binary_flat_hilbert_pair_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    apolarHilbertValue lambda 2 4 = 3 ∧
      apolarHilbertValue lambda 3 3 = 3 := by
  have hE₂ : Module.finrank ℝ (essentialQuadrics lambda) = 3 :=
    finrank_essentialQuadrics_eq_three_of_hilbert_one_eq_two lambda h1
  have hE₃ : Module.finrank ℝ (essentialCubics lambda) = 4 :=
    finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1
  have hQ₃ : Module.finrank ℝ (binaryCubicApolarKernel lambda) = 1 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3, hE₃] at hdim
    omega
  have hQ₂bot : binaryQuadraticApolarKernel lambda = ⊥ := by
    by_contra hne
    have htwo := two_le_finrank_binaryCubicKernel_of_quadraticKernel_ne_bot
      lambda h1 hne
    omega
  have h2rel := hilbert_two_add_finrank_binaryQuadraticApolarKernel lambda
  rw [hQ₂bot, hE₂] at h2rel
  simp at h2rel
  exact ⟨h2rel, h3⟩

/-- Residual binary specialization of `binary_flat_hilbert_pair_22`. -/
theorem residual_binary_flat_hilbert_pair_22_of_rank_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 2) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 2 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 2 := by
  apply binary_flat_hilbert_pair_22 (residualFunctional B p u) h1
  rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
    hrank]

/-- Residual binary specialization of `binary_flat_hilbert_pair_33`. -/
theorem residual_binary_flat_hilbert_pair_33_of_rank_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
  apply binary_flat_hilbert_pair_33 (residualFunctional B p u) h1
  rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
    hrank]

end TernarySextic
