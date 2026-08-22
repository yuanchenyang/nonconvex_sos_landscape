import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The five-pivot first-coordinate triangle with the `xz²` pivot removed.

Here the common factor is a general linear form `x + a y + b z`: the five
rows are `ℓ · h` for `h` in the hyperplane of quadrics vanishing at a
point with nonzero `z`-coordinate. -/

theorem cubicExponent_mem_firstVariableTriangleErase10_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentFirstVariableTriangleErase10 →
        e = cubicExponent11 ∨ e = cubicExponent12 ∨
          e = cubicExponent20 ∨ e = cubicExponent21 ∨
          e = cubicExponent30 := by
  native_decide

theorem quarticExponent_mem_shadow_firstVariableTriangleErase10_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentFirstVariableTriangleErase10 →
        e = quarticExponent11 ∨ e = quarticExponent12 ∨
          e = quarticExponent13 ∨ e = quarticExponent20 ∨
          e = quarticExponent21 ∨ e = quarticExponent22 ∨
          e = quarticExponent30 ∨ e = quarticExponent31 ∨
          e = quarticExponent40 := by
  native_decide

/-- Bounded exponent pairs of different degree bounds with the same
coordinates give the same monomial index. -/
private theorem firstVariableErase10_index_eq
    {d e : ℕ} (a : BoundedExponentPair d) (b : BoundedExponentPair e)
    (h0 : (a.1 0).val = (b.1 0).val) (h1 : (a.1 1).val = (b.1 1).val) :
    boundedExponentFinsupp a = boundedExponentFinsupp b := by
  ext i
  rw [boundedExponentFinsupp_apply, boundedExponentFinsupp_apply]
  fin_cases i
  · exact h0
  · exact h1

/-- On a minimal product space, its exact finite monomial shadow is a set
of injective coefficient coordinates. -/
private theorem ReducedCubicShadowData.firstVariableErase10_eq_zero_of_shadow_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  have hbounded :
      boundedExponentFinsupp (formLeadingExponent f hf) =
        MonomialOrder.lex.degree f.1 := by
    ext i
    rw [boundedExponentFinsupp_apply]
    exact formLeadingExponent_val f hf i
  have hleadzero := hcoeff (formLeadingExponent f hf) hleadmem
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff : f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  apply hleadCoeff
  rw [← hbounded]
  exact hleadzero

private theorem firstVariableErase10_coeff_mul_C (m : Fin 2 →₀ ℕ) (a : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.coeff m (p * MvPolynomial.C a) =
      MvPolynomial.coeff m p * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

/-- The five reduced rows in the `xz²`-missing equality shape share one
nonzero tagged linear factor `x + a y + b z`. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_firstVariableErase10
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase10)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hshadow : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        e = quarticExponent11 ∨ e = quarticExponent12 ∨
          e = quarticExponent13 ∨ e = quarticExponent20 ∨
          e = quarticExponent21 ∨ e = quarticExponent22 ∨
          e = quarticExponent30 ∨ e = quarticExponent31 ∨
          e = quarticExponent40 := by
    rw [hshape]
    exact quarticExponent_mem_shadow_firstVariableTriangleErase10_cases
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let q30 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
  have hself : ∀ (q : Form 3) (e : CubicExponent)
      (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3) →
      q.1.coeff (boundedExponentFinsupp e) = 1 := by
    intro q e he hq
    subst q
    exact D.coeff_basisIndexOfExponent_self e he
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  -- diagonal entries
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 :=
    hself q11 cubicExponent11 he11 rfl
  have hq12_12 : q12.1.coeff (boundedExponentFinsupp cubicExponent12) = 1 :=
    hself q12 cubicExponent12 he12 rfl
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 :=
    hself q20 cubicExponent20 he20 rfl
  have hq21_21 : q21.1.coeff (boundedExponentFinsupp cubicExponent21) = 1 :=
    hself q21 cubicExponent21 he21 rfl
  have hq30_30 : q30.1.coeff (boundedExponentFinsupp cubicExponent30) = 1 :=
    hself q30 cubicExponent30 he30 rfl
  -- off-diagonal pivot entries
  have hq11_12 := hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
    (by native_decide)
  have hq11_20 := hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
    (by native_decide)
  have hq11_21 := hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
    (by native_decide)
  have hq11_30 := hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
    (by native_decide)
  have hq12_11 := hzero q12 cubicExponent12 cubicExponent11 he12 he11 rfl
    (by native_decide)
  have hq12_20 := hzero q12 cubicExponent12 cubicExponent20 he12 he20 rfl
    (by native_decide)
  have hq12_21 := hzero q12 cubicExponent12 cubicExponent21 he12 he21 rfl
    (by native_decide)
  have hq12_30 := hzero q12 cubicExponent12 cubicExponent30 he12 he30 rfl
    (by native_decide)
  have hq20_11 := hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
    (by native_decide)
  have hq20_12 := hzero q20 cubicExponent20 cubicExponent12 he20 he12 rfl
    (by native_decide)
  have hq20_21 := hzero q20 cubicExponent20 cubicExponent21 he20 he21 rfl
    (by native_decide)
  have hq20_30 := hzero q20 cubicExponent20 cubicExponent30 he20 he30 rfl
    (by native_decide)
  have hq21_11 := hzero q21 cubicExponent21 cubicExponent11 he21 he11 rfl
    (by native_decide)
  have hq21_12 := hzero q21 cubicExponent21 cubicExponent12 he21 he12 rfl
    (by native_decide)
  have hq21_20 := hzero q21 cubicExponent21 cubicExponent20 he21 he20 rfl
    (by native_decide)
  have hq21_30 := hzero q21 cubicExponent21 cubicExponent30 he21 he30 rfl
    (by native_decide)
  have hq30_11 := hzero q30 cubicExponent30 cubicExponent11 he30 he11 rfl
    (by native_decide)
  have hq30_12 := hzero q30 cubicExponent30 cubicExponent12 he30 he12 rfl
    (by native_decide)
  have hq30_20 := hzero q30 cubicExponent30 cubicExponent20 he30 he20 rfl
    (by native_decide)
  have hq30_21 := hzero q30 cubicExponent30 cubicExponent21 he30 he21 rfl
    (by native_decide)
  -- free coefficients
  obtain ⟨c10, hc10⟩ : ∃ a : ℝ,
      q11.1.coeff (boundedExponentFinsupp cubicExponent10) = a := ⟨_, rfl⟩
  obtain ⟨c02, hc02⟩ : ∃ a : ℝ,
      q11.1.coeff (boundedExponentFinsupp cubicExponent02) = a := ⟨_, rfl⟩
  obtain ⟨c01, hc01⟩ : ∃ a : ℝ,
      q11.1.coeff (boundedExponentFinsupp cubicExponent01) = a := ⟨_, rfl⟩
  obtain ⟨d10, hd10⟩ : ∃ a : ℝ,
      q20.1.coeff (boundedExponentFinsupp cubicExponent10) = a := ⟨_, rfl⟩
  -- quartic-to-cubic index identifications
  have hi02 := firstVariableErase10_index_eq quarticExponent02
    cubicExponent02 (by decide) (by decide)
  have hi03 := firstVariableErase10_index_eq quarticExponent03
    cubicExponent03 (by decide) (by decide)
  have hi10 := firstVariableErase10_index_eq quarticExponent10
    cubicExponent10 (by decide) (by decide)
  have hi11 := firstVariableErase10_index_eq quarticExponent11
    cubicExponent11 (by decide) (by decide)
  have hi12 := firstVariableErase10_index_eq quarticExponent12
    cubicExponent12 (by decide) (by decide)
  have hi20 := firstVariableErase10_index_eq quarticExponent20
    cubicExponent20 (by decide) (by decide)
  have hi21 := firstVariableErase10_index_eq quarticExponent21
    cubicExponent21 (by decide) (by decide)
  have hi30 := firstVariableErase10_index_eq quarticExponent30
    cubicExponent30 (by decide) (by decide)
  have hdeg04 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent04) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hdeg13 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent13) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hdeg22 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent22) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hdeg31 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent31) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hdeg40 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent40) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hmem : ∀ (e : CubicExponent) (he : e ∈ D.exponentSet) (ℓ : Form 1),
      formMul ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3) ℓ ∈
        submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := fun e he ℓ ↦
    formMul_mem_submoduleProduct
      (D.basis (D.basisIndexOfExponent e he)).2 (by simp)
  -- first relation: `z q₁₂ = y q₁₁ - c₁₀ z q₁₁`
  let F1 : Form 4 := formMul q12 homogenizingLinearForm -
      formMul q11 (variableLinearForm 1) +
      c10 • formMul q11 homogenizingLinearForm
  have hF1P : F1 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    exact Submodule.add_mem _ (Submodule.sub_mem _ (hmem _ he12 _) (hmem _ he11 _))
      (Submodule.smul_mem _ _ (hmem _ he11 _))
  have hF1coeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F1.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F1, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hi11, hq12_11, hc10, hq11_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hi12, hq12_12, hq11_11, hq11_12]
      ring
    · rw [hdeg13 q12, coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq11_12, hdeg13 q11]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi20, hq12_20, hq11_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hi21, hq12_21, hq11_20, hq11_21]
      ring
    · rw [hdeg22 q12, coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq11_21, hdeg22 q11]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi30, hq12_30, hq11_30]
      ring
    · rw [hdeg31 q12, coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq11_30, hdeg31 q11]
      ring
    · rw [hdeg40 q12, coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hdeg40 q11]
      ring
  have hF1 : F1 = 0 :=
    D.firstVariableErase10_eq_zero_of_shadow_coeff_zero hcard hF1P hF1coeff
  -- the `y³` coefficient of `q₁₁` vanishes
  have hq11_03 : q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
    have h := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hF1
    simp only [F1, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing,
      Submodule.coe_zero, MvPolynomial.coeff_zero] at h
    rw [hdeg04 q12, coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide),
      hdeg04 q11] at h
    linear_combination -h
  -- second relation:
  -- `x q₁₁ - c₀₂ y q₁₁ + (d₁₀ - b) z q₁₁ = y q₂₀ + c₁₀ z q₂₀`
  let F2 : Form 4 := formMul q11 (variableLinearForm 0) -
      c02 • formMul q11 (variableLinearForm 1) +
      (d10 - (c01 - c02 * c10)) • formMul q11 homogenizingLinearForm -
      formMul q20 (variableLinearForm 1) -
      c10 • formMul q20 homogenizingLinearForm
  have hF2P : F2 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (hmem _ he11 _) (Submodule.smul_mem _ _ (hmem _ he11 _)))
      (Submodule.smul_mem _ _ (hmem _ he11 _))) (hmem _ he20 _))
      (Submodule.smul_mem _ _ (hmem _ he20 _))
  have hF2coeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F2.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F2, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hi11, hc01, hc10, hq11_11, hd10, hq20_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hi12, hc02, hq11_11, hq11_12, hq20_11, hq20_12]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq11_03, hq11_12, hdeg13 q11, hq20_12, hdeg13 q20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi20, hc10, hq11_20, hq20_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hi21, hq11_11, hq11_20, hq11_21, hq20_20, hq20_21]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq11_12, hq11_21, hdeg22 q11, hq20_21, hdeg22 q20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi30, hq11_20, hq11_30, hq20_30]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq11_21, hq11_30, hdeg31 q11, hq20_30, hdeg31 q20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hq11_30, hdeg40 q11, hdeg40 q20]
      ring
  have hF2 : F2 = 0 :=
    D.firstVariableErase10_eq_zero_of_shadow_coeff_zero hcard hF2P hF2coeff
  have hF2at : ∀ e : QuarticExponent,
      (formMul q11 (variableLinearForm 0)).1.coeff (boundedExponentFinsupp e) -
        c02 * (formMul q11 (variableLinearForm 1)).1.coeff
          (boundedExponentFinsupp e) +
        (d10 - (c01 - c02 * c10)) * q11.1.coeff (boundedExponentFinsupp e) -
        (formMul q20 (variableLinearForm 1)).1.coeff (boundedExponentFinsupp e) -
        c10 * q20.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e
    have h := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp e)) hF2
    simpa only [F2, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing,
      Submodule.coe_zero, MvPolynomial.coeff_zero] using h
  -- tail coefficients of `q₁₁` and `q₂₀`
  have hq11_00 : q11.1.coeff (boundedExponentFinsupp cubicExponent00) =
      (c01 - c02 * c10) * c10 := by
    have h := hF2at quarticExponent10
    rw [coeff_formMul_variable_at_bounded q11 quarticExponent10
        cubicExponent00 0 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      hi10, hc10, hd10] at h
    linear_combination h
  have hq20_03 : q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
    have h := hF2at quarticExponent04
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide),
      hdeg04 q11, hdeg04 q20, hq11_03] at h
    linear_combination -h
  have hq20_02 : q20.1.coeff (boundedExponentFinsupp cubicExponent02) =
      -(c02 * c02) := by
    have h := hF2at quarticExponent03
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent03
        cubicExponent02 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent03
        cubicExponent02 1 (by intro i; fin_cases i <;> decide),
      hi03, hq11_03, hq20_03, hc02] at h
    linear_combination -h
  have hq20_01 : q20.1.coeff (boundedExponentFinsupp cubicExponent01) =
      c02 * d10 - 2 * c02 * c01 + 2 * c02 * c02 * c10 := by
    have h := hF2at quarticExponent02
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent02
        cubicExponent01 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent02
        cubicExponent01 1 (by intro i; fin_cases i <;> decide),
      hi02, hc01, hc02, hq20_02] at h
    linear_combination -h
  -- third relation: `z q₂₁ = y q₂₀ - d₁₀ z q₁₁`
  let F3 : Form 4 := formMul q21 homogenizingLinearForm -
      formMul q20 (variableLinearForm 1) +
      d10 • formMul q11 homogenizingLinearForm
  have hF3P : F3 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    exact Submodule.add_mem _ (Submodule.sub_mem _ (hmem _ he21 _) (hmem _ he20 _))
      (Submodule.smul_mem _ _ (hmem _ he11 _))
  have hF3coeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F3.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F3, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hi11, hq21_11, hd10, hq11_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hi12, hq21_12, hq20_11, hq11_12]
      ring
    · rw [hdeg13 q21, coeff_formMul_variable_at_bounded q20 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq20_12, hdeg13 q11]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi20, hq21_20, hq11_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hi21, hq21_21, hq20_20, hq11_21]
      ring
    · rw [hdeg22 q21, coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq20_21, hdeg22 q11]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi30, hq21_30, hq11_30]
      ring
    · rw [hdeg31 q21, coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq20_30, hdeg31 q11]
      ring
    · rw [hdeg40 q21, coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hdeg40 q11]
      ring
  have hF3 : F3 = 0 :=
    D.firstVariableErase10_eq_zero_of_shadow_coeff_zero hcard hF3P hF3coeff
  -- fourth relation:
  -- `z q₃₀ = x q₂₀ - d₁₀ z q₂₀ + c₀₂² y q₁₁ + K z q₁₁`
  let F4 : Form 4 := formMul q30 homogenizingLinearForm -
      formMul q20 (variableLinearForm 0) +
      d10 • formMul q20 homogenizingLinearForm -
      (c02 * c02) • formMul q11 (variableLinearForm 1) -
      (c02 * (2 * (c01 - c02 * c10) - d10 - c02 * c10)) •
        formMul q11 homogenizingLinearForm
  have hF4P : F4 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (hmem _ he30 _) (hmem _ he20 _))
      (Submodule.smul_mem _ _ (hmem _ he20 _)))
      (Submodule.smul_mem _ _ (hmem _ he11 _)))
      (Submodule.smul_mem _ _ (hmem _ he11 _))
  have hF4coeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F4.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F4, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hi11, hq30_11, hq20_01, hq20_11, hc10, hq11_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hi12, hq30_12, hq20_02, hq20_12, hq11_11, hq11_12]
      ring
    · rw [hdeg13 q30, coeff_formMul_variable_at_bounded q20 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq20_03, hdeg13 q20, hq11_12, hdeg13 q11]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi20, hq30_20, hd10, hq20_20, hq11_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hi21, hq30_21, hq20_11, hq20_21, hq11_20, hq11_21]
      ring
    · rw [hdeg22 q30, coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq20_12, hdeg22 q20, hq11_21, hdeg22 q11]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hi30, hq30_30, hq20_20, hq20_30, hq11_30]
      ring
    · rw [hdeg31 q30, coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq20_21, hdeg31 q20, hq11_30, hdeg31 q11]
      ring
    · rw [hdeg40 q30, coeff_formMul_variable_at_bounded q20 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hq20_30, hdeg40 q20, hdeg40 q11]
      ring
  have hF4 : F4 = 0 :=
    D.firstVariableErase10_eq_zero_of_shadow_coeff_zero hcard hF4P hF4coeff
  -- the linear forms
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let z : Form 1 := homogenizingLinearForm
  let ell : Form 1 := x + c02 • y + (c01 - c02 * c10) • z
  let W : Form 1 := y + c10 • z
  let W' : Form 1 := y - c10 • z
  let M : Form 1 := x - c02 • y + (d10 - (c01 - c02 * c10)) • z
  let K : ℝ := c02 * (2 * (c01 - c02 * c10) - d10 - c02 * c10)
  let h11 : Form 2 := formMul W z
  let h12 : Form 2 := formMul W W'
  let h20 : Form 2 := formMul M z
  let h21 : Form 2 := formMul M y - d10 • formMul W z
  let h30 : Form 2 := formMul M x - d10 • formMul M z +
    (c02 * c02) • formMul W y + K • formMul W z
  -- factorization of `q₁₁` from its coefficient table
  have hf11 : q11 = formMul ell h11 := by
    apply form_ext_of_bounded_coeff
    intro e
    rcases cubicExponent_cases e with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [hq11_11, hc10, hc02, hc01, hq11_00, hq11_03, hq11_12, hq11_20,
        hq11_21, hq11_30]
      simp [ell, h11, W, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul,
        add_mul, mul_add, sub_mul, MvPolynomial.coeff_X',
        MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C_mul,
        firstVariableErase10_coeff_mul_C, Finsupp.ext_iff, Fin.forall_fin_two,
        Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent00, cubicExponent01, cubicExponent02, cubicExponent03,
        cubicExponent10, cubicExponent11, cubicExponent12, cubicExponent20,
        cubicExponent21, cubicExponent30]
  -- polynomial forms of the relations
  have hv11 := congrArg Subtype.val hf11
  have hv1 := congrArg Subtype.val hF1
  have hv2 := congrArg Subtype.val hF2
  have hv3 := congrArg Subtype.val hF3
  have hv4 := congrArg Subtype.val hF4
  simp [F1, F2, F3, F4, ell, h11, W, x, y, z, formMul, variableLinearForm,
    homogenizingLinearForm, MvPolynomial.smul_eq_C_mul] at hv11 hv1 hv2 hv3 hv4
  have hW : (MvPolynomial.X 1 + MvPolynomial.C c10 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
    simp [MvPolynomial.coeff_C, Finsupp.ext_iff, Fin.forall_fin_two] at this
  have hv20 : q20.1 = (MvPolynomial.X 0 + MvPolynomial.C c02 * MvPolynomial.X 1 +
      (MvPolynomial.C c01 - MvPolynomial.C c02 * MvPolynomial.C c10)) *
      (MvPolynomial.X 0 - MvPolynomial.C c02 * MvPolynomial.X 1 +
        (MvPolynomial.C d10 - (MvPolynomial.C c01 - MvPolynomial.C c02 * MvPolynomial.C c10))) := by
    apply mul_left_cancel₀ hW
    rw [hv11] at hv2
    linear_combination -hv2
  have hf12 : q12 = formMul ell h12 := by
    apply Subtype.ext
    simp [ell, h12, W, W', x, y, z, formMul, variableLinearForm,
      homogenizingLinearForm, MvPolynomial.smul_eq_C_mul]
    linear_combination hv1 + (MvPolynomial.X 1 - MvPolynomial.C c10) * hv11
  have hf20 : q20 = formMul ell h20 := by
    apply Subtype.ext
    simp [ell, h20, M, x, y, z, formMul, variableLinearForm,
      homogenizingLinearForm, MvPolynomial.smul_eq_C_mul]
    linear_combination hv20
  have hf21 : q21 = formMul ell h21 := by
    apply Subtype.ext
    simp [ell, h21, M, W, x, y, z, formMul, variableLinearForm,
      homogenizingLinearForm, MvPolynomial.smul_eq_C_mul]
    linear_combination hv3 + MvPolynomial.X 1 * hv20 - MvPolynomial.C d10 * hv11
  have hf30 : q30 = formMul ell h30 := by
    apply Subtype.ext
    simp [ell, h30, M, W, K, x, y, z, formMul, variableLinearForm,
      homogenizingLinearForm, MvPolynomial.smul_eq_C_mul]
    linear_combination hv4 + (MvPolynomial.X 0 - MvPolynomial.C d10) * hv20 +
      (MvPolynomial.C c02 * MvPolynomial.C c02 * MvPolynomial.X 1 +
        MvPolynomial.C c02 * (MvPolynomial.C 2 *
          (MvPolynomial.C c01 - MvPolynomial.C c02 * MvPolynomial.C c10) -
          MvPolynomial.C d10 - MvPolynomial.C c02 * MvPolynomial.C c10)) * hv11
  have hell : ell ≠ 0 := by
    intro h
    have := congrArg (fun f : Form 1 ↦ f.1.coeff (Finsupp.single 0 1)) h
    simp [ell, x, y, z, variableLinearForm, homogenizingLinearForm,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_X',
      Finsupp.ext_iff, Fin.forall_fin_two] at this
  apply D.hasCommonLinearFactor_of_basis ell hell
  intro i
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heShape : e ∈ cubicExponentFirstVariableTriangleErase10 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_firstVariableTriangleErase10_cases e heShape with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨h11, hf11⟩
  · exact ⟨h12, hf12⟩
  · exact ⟨h20, hf20⟩
  · exact ⟨h21, hf21⟩
  · exact ⟨h30, hf30⟩

end TernarySextic
