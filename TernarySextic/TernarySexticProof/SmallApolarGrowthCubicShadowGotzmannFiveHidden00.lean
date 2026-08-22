import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The hidden-coordinate equality triangle with the `z³` pivot removed. -/

theorem cubicExponent_mem_homogenizingTriangleErase00_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentHomogenizingTriangleErase00 →
        e = cubicExponent01 ∨ e = cubicExponent02 ∨
          e = cubicExponent10 ∨ e = cubicExponent11 ∨
          e = cubicExponent20 := by
  native_decide

theorem quarticExponent_mem_shadow_homogenizingTriangleErase00_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase00 →
        e = quarticExponent01 ∨ e = quarticExponent02 ∨
          e = quarticExponent03 ∨ e = quarticExponent10 ∨
          e = quarticExponent11 ∨ e = quarticExponent12 ∨
          e = quarticExponent20 ∨ e = quarticExponent21 ∨
          e = quarticExponent30 := by
  native_decide

/-- Bounded exponent pairs of different degree bounds with the same
coordinates give the same monomial index. -/
theorem boundedExponentFinsupp_eq_of_coordinates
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
theorem ReducedCubicShadowData.eq_zero_of_exactShadow_bounded_coeff_zero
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

/-- In the hidden triangle missing `z³`, the only possible cubic tails of
the `xz²`, `xyz` and `x²z` rows all vanish. -/
theorem ReducedCubicShadowData.homogenizingErase00_tail_coefficients_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase00)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    q10.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent12) = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hshadow : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        e = quarticExponent01 ∨ e = quarticExponent02 ∨
          e = quarticExponent03 ∨ e = quarticExponent10 ∨
          e = quarticExponent11 ∨ e = quarticExponent12 ∨
          e = quarticExponent20 ∨ e = quarticExponent21 ∨
          e = quarticExponent30 := by
    rw [hshape]
    exact quarticExponent_mem_shadow_homogenizingTriangleErase00_cases
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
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
  have hlt : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      boundedExponentFinsupp e0 ≺[MonomialOrder.lex]
        boundedExponentFinsupp e →
      q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 hq horder
    subst q
    exact D.coeff_basisIndexOfExponent_of_lt e0 e he0 horder
  -- diagonal entries
  have hq01_01 : q01.1.coeff (boundedExponentFinsupp cubicExponent01) = 1 :=
    hself q01 cubicExponent01 he01 rfl
  have hq02_02 : q02.1.coeff (boundedExponentFinsupp cubicExponent02) = 1 :=
    hself q02 cubicExponent02 he02 rfl
  have hq10_10 : q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 :=
    hself q10 cubicExponent10 he10 rfl
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 :=
    hself q11 cubicExponent11 he11 rfl
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 :=
    hself q20 cubicExponent20 he20 rfl
  -- off-diagonal pivot entries
  have hq01_02 := hzero q01 cubicExponent01 cubicExponent02 he01 he02 rfl
    (by native_decide)
  have hq01_10 := hzero q01 cubicExponent01 cubicExponent10 he01 he10 rfl
    (by native_decide)
  have hq01_11 := hzero q01 cubicExponent01 cubicExponent11 he01 he11 rfl
    (by native_decide)
  have hq01_20 := hzero q01 cubicExponent01 cubicExponent20 he01 he20 rfl
    (by native_decide)
  have hq02_01 := hzero q02 cubicExponent02 cubicExponent01 he02 he01 rfl
    (by native_decide)
  have hq02_10 := hzero q02 cubicExponent02 cubicExponent10 he02 he10 rfl
    (by native_decide)
  have hq02_11 := hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
    (by native_decide)
  have hq02_20 := hzero q02 cubicExponent02 cubicExponent20 he02 he20 rfl
    (by native_decide)
  have hq10_01 := hzero q10 cubicExponent10 cubicExponent01 he10 he01 rfl
    (by native_decide)
  have hq10_02 := hzero q10 cubicExponent10 cubicExponent02 he10 he02 rfl
    (by native_decide)
  have hq10_11 := hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
    (by native_decide)
  have hq10_20 := hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
    (by native_decide)
  have hq11_01 := hzero q11 cubicExponent11 cubicExponent01 he11 he01 rfl
    (by native_decide)
  have hq11_02 := hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
    (by native_decide)
  have hq11_10 := hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
    (by native_decide)
  have hq11_20 := hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
    (by native_decide)
  have hq20_01 := hzero q20 cubicExponent20 cubicExponent01 he20 he01 rfl
    (by native_decide)
  have hq20_02 := hzero q20 cubicExponent20 cubicExponent02 he20 he02 rfl
    (by native_decide)
  have hq20_10 := hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
    (by native_decide)
  have hq20_11 := hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
    (by native_decide)
  -- entries above the leading exponent
  have hq01_03 := hlt q01 cubicExponent01 cubicExponent03 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq01_12 := hlt q01 cubicExponent01 cubicExponent12 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq01_21 := hlt q01 cubicExponent01 cubicExponent21 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq01_30 := hlt q01 cubicExponent01 cubicExponent30 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_03 := hlt q02 cubicExponent02 cubicExponent03 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq02_12 := hlt q02 cubicExponent02 cubicExponent12 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_21 := hlt q02 cubicExponent02 cubicExponent21 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_30 := hlt q02 cubicExponent02 cubicExponent30 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq10_12 := hlt q10 cubicExponent10 cubicExponent12 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq10_21 := hlt q10 cubicExponent10 cubicExponent21 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq10_30 := hlt q10 cubicExponent10 cubicExponent30 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_12 := hlt q11 cubicExponent11 cubicExponent12 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_21 := hlt q11 cubicExponent11 cubicExponent21 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 := hlt q11 cubicExponent11 cubicExponent30 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq20_21 := hlt q20 cubicExponent20 cubicExponent21 he20 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq20_30 := hlt q20 cubicExponent20 cubicExponent30 he20 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  -- free coefficients
  obtain ⟨a2, ha2⟩ : ∃ a : ℝ,
      q02.1.coeff (boundedExponentFinsupp cubicExponent00) = a := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a : ℝ,
      q10.1.coeff (boundedExponentFinsupp cubicExponent00) = a := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a : ℝ,
      q11.1.coeff (boundedExponentFinsupp cubicExponent00) = a := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ a : ℝ,
      q20.1.coeff (boundedExponentFinsupp cubicExponent00) = a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ a : ℝ,
      q10.1.coeff (boundedExponentFinsupp cubicExponent03) = a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ a : ℝ,
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ a : ℝ,
      q20.1.coeff (boundedExponentFinsupp cubicExponent03) = a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ a : ℝ,
      q20.1.coeff (boundedExponentFinsupp cubicExponent12) = a := ⟨_, rfl⟩
  -- quartic-to-cubic index identifications
  have hc01 := boundedExponentFinsupp_eq_of_coordinates quarticExponent01
    cubicExponent01 (by decide) (by decide)
  have hc02 := boundedExponentFinsupp_eq_of_coordinates quarticExponent02
    cubicExponent02 (by decide) (by decide)
  have hc03 := boundedExponentFinsupp_eq_of_coordinates quarticExponent03
    cubicExponent03 (by decide) (by decide)
  have hc10 := boundedExponentFinsupp_eq_of_coordinates quarticExponent10
    cubicExponent10 (by decide) (by decide)
  have hc11 := boundedExponentFinsupp_eq_of_coordinates quarticExponent11
    cubicExponent11 (by decide) (by decide)
  have hc12 := boundedExponentFinsupp_eq_of_coordinates quarticExponent12
    cubicExponent12 (by decide) (by decide)
  have hc20 := boundedExponentFinsupp_eq_of_coordinates quarticExponent20
    cubicExponent20 (by decide) (by decide)
  have hc21 := boundedExponentFinsupp_eq_of_coordinates quarticExponent21
    cubicExponent21 (by decide) (by decide)
  have hc30 := boundedExponentFinsupp_eq_of_coordinates quarticExponent30
    cubicExponent30 (by decide) (by decide)
  have hdeg04 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent04) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hdeg13 : ∀ q : Form 3,
      q.1.coeff (boundedExponentFinsupp quarticExponent13) = 0 := fun q ↦
    form_coeff_eq_zero_of_visibleDegree_gt q _
      (by rw [boundedExponentFinsupp_sum]; decide)
  have hmem : ∀ (e : CubicExponent) (he : e ∈ D.exponentSet) (ℓ : Form 1),
      formMul ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3) ℓ ∈
        submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := fun e he ℓ ↦
    formMul_mem_submoduleProduct
      (D.basis (D.basisIndexOfExponent e he)).2 (by simp)
  -- first relation: the `y³` coefficient of the `xz²` row
  let Gu : Form 4 := formMul q10 (variableLinearForm 1) -
      formMul q11 homogenizingLinearForm +
      v • formMul q02 (variableLinearForm 1) -
      (a3 + v * a2) • formMul q01 homogenizingLinearForm
  have hGuP : Gu ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (hmem _ he10 _) (hmem _ he11 _)) (Submodule.smul_mem _ _ (hmem _ he02 _)))
      (Submodule.smul_mem _ _ (hmem _ he01 _))
  have hGucoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        Gu.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Gu, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), ha3,
        coeff_formMul_variable_at_bounded q02 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), ha2,
        hc01, hq11_01, hq01_01]
      ring
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq10_01,
        coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq02_01,
        hc02, hq11_02, hq01_02]
      ring
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq10_02,
        coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq02_02,
        hc03, hv, hq01_03]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc10, hq11_10, hq01_10]
      ring
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq10_10,
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq02_10,
        hc11, hq11_11, hq01_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq10_11,
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq02_11,
        hc12, hq11_12, hq01_12]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc20, hq11_20, hq01_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq10_20,
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq02_20,
        hc21, hq11_21, hq01_21]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc30, hq11_30, hq01_30]
      ring
  have hGuzero := D.eq_zero_of_exactShadow_bounded_coeff_zero hcard hGuP hGucoeff
  have huzero : u = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hGuzero
    change Gu.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [Gu, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing] at hcoeff
    rw [coeff_formMul_variable_at_bounded q10 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hu,
      coeff_formMul_variable_at_bounded q02 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hq02_03,
      hdeg04, hdeg04] at hcoeff
    simpa using hcoeff
  -- second relation: the `y³` coefficient of the `xyz` row
  let Gv : Form 4 := formMul q02 (variableLinearForm 0) -
      formMul q11 (variableLinearForm 1) -
      a2 • formMul q10 homogenizingLinearForm +
      a4 • formMul q01 homogenizingLinearForm
  have hGvP : Gv ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem _ he02 _) (hmem _ he11 _)) (Submodule.smul_mem _ _ (hmem _ he10 _)))
      (Submodule.smul_mem _ _ (hmem _ he01 _))
  have hGvcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        Gv.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Gv, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), ha4,
        hc01, hq10_01, hq01_01]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq11_01,
        hc02, hq10_02, hq01_02]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq11_02,
        hc03, hu, huzero, hq01_03]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), ha2,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc10, hq10_10, hq01_10]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq02_01,
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq11_10,
        hc11, hq10_11, hq01_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq02_02,
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11,
        hc12, hq10_12, hq01_12]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq02_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc20, hq10_20, hq01_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq02_11,
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20,
        hc21, hq10_21, hq01_21]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq02_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc30, hq10_30, hq01_30]
      ring
  have hGvzero := D.eq_zero_of_exactShadow_bounded_coeff_zero hcard hGvP hGvcoeff
  have hvzero : v = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hGvzero
    change Gv.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [Gv, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hv,
      hdeg04, hdeg04] at hcoeff
    simpa using hcoeff
  -- third relation: the `y³` and `xy²` coefficients of the `x²z` row
  let Gw : Form 4 := formMul q11 (variableLinearForm 0) -
      formMul q20 (variableLinearForm 1) -
      a4 • formMul q10 homogenizingLinearForm +
      a5 • formMul q01 homogenizingLinearForm
  have hGwP : Gw ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem _ he11 _) (hmem _ he20 _)) (Submodule.smul_mem _ _ (hmem _ he10 _)))
      (Submodule.smul_mem _ _ (hmem _ he01 _))
  have hGwcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        Gw.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases hshadow e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Gw, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), ha5,
        hc01, hq10_01, hq01_01]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq20_01,
        hc02, hq10_02, hq01_02]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq20_02,
        hc03, hu, huzero, hq01_03]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), ha4,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc10, hq10_10, hq01_10]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq11_01,
        coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq20_10,
        hc11, hq10_11, hq01_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq11_02,
        coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq20_11,
        hc12, hq10_12, hq01_12]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq11_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc20, hq10_20, hq01_20]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq11_11,
        coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq20_20,
        hc21, hq10_21, hq01_21]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq11_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        hc30, hq10_30, hq01_30]
      ring
  have hGwzero := D.eq_zero_of_exactShadow_bounded_coeff_zero hcard hGwP hGwcoeff
  have hwzero : w = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hGwzero
    change Gw.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [Gw, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hw,
      hdeg04, hdeg04] at hcoeff
    simpa using hcoeff
  have htzero : t = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent13)) hGwzero
    change Gw.1.coeff (boundedExponentFinsupp quarticExponent13) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent13) at hcoeff
    simp only [Gw, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, smul_eq_mul, coeff_formMul_homogenizing] at hcoeff
    rw [coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent03 0 (by intro i; fin_cases i <;> decide), hv, hvzero,
      coeff_formMul_variable_at_bounded q20 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide), ht,
      hdeg13, hdeg13] at hcoeff
    simpa using hcoeff
  exact ⟨hu.trans huzero, hv.trans hvzero, hw.trans hwzero, ht.trans htzero⟩

/-- Every reduced cubic basis vector in the hidden triangle missing `z³`
has visible degree at most two. -/
theorem ReducedCubicShadowData.homogenizingErase00_basis_totalDegree_le_two
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase00)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    (i : D.index) :
    (((D.basis i).1 : Form 3).1).totalDegree ≤ 2 := by
  classical
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heShape : e ∈ cubicExponentHomogenizingTriangleErase00 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  have htail := D.homogenizingErase00_tail_coefficients_zero hshape hcard
  apply cubic_totalDegree_le_two_of_degree_three_coeff_zero
  intro s hs
  have hsLe : s.sum (fun _ n ↦ n) ≤ 3 := hs.le
  generalize htDef : boundedExponentPairOfFinsupp 3 s hsLe = t
  have htFinsupp : boundedExponentFinsupp t = s := by
    rw [← htDef]
    exact boundedExponentFinsupp_ofFinsupp 3 s hsLe
  have htDegree : (t.1 0).val + (t.1 1).val = 3 := by
    rw [← htFinsupp, boundedExponentFinsupp_sum] at hs
    exact hs
  rw [← htFinsupp]
  rcases cubicExponent_mem_homogenizingTriangleErase00_cases e heShape with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
    rcases cubicExponent_degree_three_cases t htDegree with
      rfl | rfl | rfl | rfl
  all_goals
    first
    | simpa using D.coeff_basisIndexOfExponent_of_lt _ _ _ (by
        first
        | exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
        | exact boundedExponentFinsupp_lex_lt_of_second _ _
            (by decide) (by decide))
    | simpa using htail.1
    | simpa using htail.2.1
    | simpa using htail.2.2.1
    | simpa using htail.2.2.2

/-- A five-dimensional minimal hidden-coordinate shadow missing the `z³`
pivot has the hidden coordinate as a common linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_homogenizingErase00
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase00)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  let q : D.index → Form 2 := fun i ↦
    ⟨(((D.basis i).1 : Form 3).1),
      D.homogenizingErase00_basis_totalDegree_le_two hshape hcard i⟩
  have hbasisFactor : ∀ i : D.index,
      ((D.basis i).1 : Form 3) =
        formMul homogenizingLinearForm (q i) := by
    intro i
    apply Subtype.ext
    simp [q, formMul, homogenizingLinearForm]
  apply D.hasCommonLinearFactor_of_basis homogenizingLinearForm
    homogenizingLinearForm_ne_zero
  intro i
  exact ⟨q i, hbasisFactor i⟩

end TernarySextic
