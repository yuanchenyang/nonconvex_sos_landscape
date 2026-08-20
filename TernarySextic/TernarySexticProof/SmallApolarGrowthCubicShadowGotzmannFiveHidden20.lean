import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveSecond21

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The hidden-coordinate equality triangle with the `x²z` pivot removed. -/

theorem cubicExponent_mem_homogenizingTriangleErase20_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentHomogenizingTriangleErase20 →
        e = cubicExponent00 ∨ e = cubicExponent01 ∨
          e = cubicExponent02 ∨ e = cubicExponent10 ∨
          e = cubicExponent11 := by
  native_decide

/-- The bounded-coordinate form of hidden-coordinate injectivity also works
for an arbitrary leading subset of the hidden triangle. -/
theorem ReducedCubicShadowData.eq_zero_of_homogenizing_bounded_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : CubicExponent,
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_homogenizing_coeff_zero_of_subset hsubset hcard hfP
  intro s hs
  have hsum : s.sum (fun _ e ↦ e) = ∑ i, s i := by
    rw [Finsupp.sum_fintype]
    intro i
    simp
  have hs' : s.sum (fun _ e ↦ e) ≤ 3 := by
    rw [hsum, Fin.sum_univ_two]
    exact hs
  rw [← boundedExponentFinsupp_ofFinsupp 3 s hs']
  exact hcoeff _

/-- In the hidden triangle missing `x²z`, the only possible cubic tails of
the `xz²` and `xyz` rows both vanish. -/
theorem ReducedCubicShadowData.homogenizingErase20_tail_coefficients_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase20)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    q10.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
  classical
  dsimp only
  have he00 : cubicExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentHomogenizingTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let u : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent03)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent03)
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
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 :=
    hself q02 cubicExponent02 he02 rfl
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 :=
    hself q10 cubicExponent10 he10 rfl
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 :=
    hself q11 cubicExponent11 he11 rfl
  have hq02_00 := hzero q02 cubicExponent02 cubicExponent00 he02 he00 rfl
    (by native_decide)
  have hq02_01 := hzero q02 cubicExponent02 cubicExponent01 he02 he01 rfl
    (by native_decide)
  have hq02_10 := hzero q02 cubicExponent02 cubicExponent10 he02 he10 rfl
    (by native_decide)
  have hq02_11 := hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
    (by native_decide)
  have hq10_00 := hzero q10 cubicExponent10 cubicExponent00 he10 he00 rfl
    (by native_decide)
  have hq10_01 := hzero q10 cubicExponent10 cubicExponent01 he10 he01 rfl
    (by native_decide)
  have hq10_02 := hzero q10 cubicExponent10 cubicExponent02 he10 he02 rfl
    (by native_decide)
  have hq10_11 := hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
    (by native_decide)
  have hq11_00 := hzero q11 cubicExponent11 cubicExponent00 he11 he00 rfl
    (by native_decide)
  have hq11_01 := hzero q11 cubicExponent11 cubicExponent01 he11 he01 rfl
    (by native_decide)
  have hq11_02 := hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
    (by native_decide)
  have hq11_10 := hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
    (by native_decide)
  have hq02_03 := hlt q02 cubicExponent02 cubicExponent03 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq02_20 := hlt q02 cubicExponent02 cubicExponent20 he02 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq10_20 := hlt q10 cubicExponent10 cubicExponent20 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_12 := hlt q11 cubicExponent11 cubicExponent12 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_20 := hlt q11 cubicExponent11 cubicExponent20 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_21 := hlt q11 cubicExponent11 cubicExponent21 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 := hlt q11 cubicExponent11 cubicExponent30 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F1 : Form 4 := formMul q11 homogenizingLinearForm -
      formMul q10 (variableLinearForm 1) -
      v • formMul q02 (variableLinearForm 1)
  have hF1P : F1 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp)
    · exact Submodule.smul_mem _ v (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp))
  have hF1coeff : ∀ e : CubicExponent,
      F1.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e
    rcases cubicExponent_cases e with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F1, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hq11_00]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq10_00,
        coeff_formMul_variable_at_bounded q02 cubicExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq02_00,
        hq11_01]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq10_01,
        coeff_formMul_variable_at_bounded q02 cubicExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq02_01,
        hq11_02]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq10_02,
        coeff_formMul_variable_at_bounded q02 cubicExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq02_02]
      simp [v]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hq11_10]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq10_10,
        coeff_formMul_variable_at_bounded q02 cubicExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq02_10,
        hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq10_11,
        coeff_formMul_variable_at_bounded q02 cubicExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq02_11,
        hq11_12]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hq11_20]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 cubicExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq10_20,
        coeff_formMul_variable_at_bounded q02 cubicExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq02_20,
        hq11_21]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 1 _
          (by rw [boundedExponentFinsupp_apply]; decide), hq11_30]
      norm_num
  have hF1zero := D.eq_zero_of_homogenizing_bounded_coeff_zero_of_subset
    hsubset hcard hF1P hF1coeff
  have hu : u = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hF1zero
    change F1.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [F1, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing] at hcoeff
    rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q10 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q02 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hq02_03] at hcoeff
    simpa [u] using hcoeff.symm
  let F2 : Form 4 := formMul q02 (variableLinearForm 0) -
      formMul q11 (variableLinearForm 1)
  have hF2P : F2 ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
  have hF2coeff : ∀ e : CubicExponent,
      F2.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e
    rcases cubicExponent_cases e with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F2, Submodule.coe_sub, MvPolynomial.coeff_sub]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq11_00]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq11_01]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq11_02]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq02_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq02_01,
        coeff_formMul_variable_at_bounded q11 cubicExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq11_10]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq02_02,
        coeff_formMul_variable_at_bounded q11 cubicExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq02_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq02_11,
        coeff_formMul_variable_at_bounded q11 cubicExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 cubicExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq02_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  have hF2zero := D.eq_zero_of_homogenizing_bounded_coeff_zero_of_subset
    hsubset hcard hF2P hF2coeff
  have hv : v = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hF2zero
    change F2.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [F2, Submodule.coe_sub, MvPolynomial.coeff_sub] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    simpa [v] using hcoeff.symm
  exact ⟨by simpa [u] using hu, by simpa [v] using hv⟩

/-- Every reduced cubic basis vector in the hidden triangle missing `x²z`
has visible degree at most two. -/
theorem ReducedCubicShadowData.homogenizingErase20_basis_totalDegree_le_two
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase20)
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
  have heShape : e ∈ cubicExponentHomogenizingTriangleErase20 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  have htail := D.homogenizingErase20_tail_coefficients_zero hshape hcard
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
  rcases cubicExponent_mem_homogenizingTriangleErase20_cases e heShape with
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
    | simpa using htail.2

/-- A five-dimensional minimal hidden-coordinate shadow missing the `x²z`
pivot has the hidden coordinate as a common linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_homogenizingErase20
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase20)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  let q : D.index → Form 2 := fun i ↦
    ⟨(((D.basis i).1 : Form 3).1),
      D.homogenizingErase20_basis_totalDegree_le_two hshape hcard i⟩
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
