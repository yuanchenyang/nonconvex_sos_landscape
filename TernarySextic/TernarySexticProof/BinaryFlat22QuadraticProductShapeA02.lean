import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowElevenBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped MonomialOrder

private theorem a02_quadraticExponent00_lt_01 :
    boundedExponentFinsupp quadraticExponent00 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent01 := by
  apply boundedExponentFinsupp_lex_lt_of_second
  · norm_num [quadraticExponent00, quadraticExponent01]
  · norm_num [quadraticExponent00, quadraticExponent01]

private theorem a02_quadraticExponent00_lt_02 :
    boundedExponentFinsupp quadraticExponent00 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent02 := by
  apply boundedExponentFinsupp_lex_lt_of_second
  · norm_num [quadraticExponent00, quadraticExponent02]
  · norm_num [quadraticExponent00, quadraticExponent02]

private theorem a02_coeff_standardQuadraticMonomials
    (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent00 then 1 else 0) ∧
    (formMul homogenizingLinearForm (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent01 then 1 else 0) ∧
    (formMul (variableLinearForm 1) (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent02 then 1 else 0) ∧
    (formMul (variableLinearForm 0) homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent10 then 1 else 0) ∧
    (formMul (variableLinearForm 0) (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent11 then 1 else 0) ∧
    (formMul (variableLinearForm 0) (variableLinearForm 0)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent20 then 1 else 0) := by
  rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [formMul, homogenizingLinearForm, variableLinearForm,
      MvPolynomial.coeff_one, MvPolynomial.coeff_X',
      MvPolynomial.coeff_X_mul', quadraticExponent00,
      quadraticExponent01, quadraticExponent02, quadraticExponent10,
      quadraticExponent11, quadraticExponent20, Finsupp.ext_iff]

private theorem a02_coeff_z2 (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm homogenizingLinearForm).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent00 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).1

private theorem a02_coeff_zy (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent01 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).2.1

private theorem a02_coeff_y2 (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 1) (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent02 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).2.2.1

private theorem a02_coeff_xz (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) homogenizingLinearForm).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent10 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).2.2.2.1

private theorem a02_coeff_xy (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent11 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).2.2.2.2.1

private theorem a02_coeff_x2 (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) (variableLinearForm 0)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent20 then 1 else 0 :=
  (a02_coeff_standardQuadraticMonomials s).2.2.2.2.2

/-- The four reduced rows in the `A02` chart have the expected six-scalar
normal form.  This is kept separate from the subsequent S-polynomial
elimination so the echelon calculation remains reusable. -/
theorem ReducedQuadraticBasisData.exists_shapeA02_normalRows
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA02) :
    ∃ (q00 q10 q11 q20 : Form 2) (a b c d e f : ℝ),
      q00 ∈ V ∧ q10 ∈ V ∧ q11 ∈ V ∧ q20 ∈ V ∧
      q00 = formMul homogenizingLinearForm homogenizingLinearForm ∧
      q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
        a • formMul homogenizingLinearForm (variableLinearForm 1) +
        b • formMul (variableLinearForm 1) (variableLinearForm 1) ∧
      q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
        c • formMul homogenizingLinearForm (variableLinearForm 1) +
        d • formMul (variableLinearForm 1) (variableLinearForm 1) ∧
      q20 = formMul (variableLinearForm 0) (variableLinearForm 0) +
        e • formMul homogenizingLinearForm (variableLinearForm 1) +
        f • formMul (variableLinearForm 1) (variableLinearForm 1) := by
  have he00 : quadraticExponent00 ∈ D.exponentSet := by
    rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by
    rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by
    rw [hshape]; native_decide
  have he20 : quadraticExponent20 ∈ D.exponentSet := by
    rw [hshape]; native_decide
  let q00 : Form 2 :=
    ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2)
  let q10 : Form 2 :=
    ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let q11 : Form 2 :=
    ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let q20 : Form 2 :=
    ((D.basis (D.basisIndexOfExponent quadraticExponent20 he20)).1 : Form 2)
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp quadraticExponent02)
  let c : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let d : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent02)
  let e : ℝ := q20.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let f : ℝ := q20.1.coeff (boundedExponentFinsupp quadraticExponent02)
  have hq00 : q00 = formMul homogenizingLinearForm homogenizingLinearForm := by
    dsimp [q00]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [a02_coeff_z2]
    · simpa only [if_pos rfl] using
        D.coeff_basisIndexOfExponent_self quadraticExponent00 he00
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent01
          he00 a02_quadraticExponent00_lt_01
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent02
          he00 a02_quadraticExponent00_lt_02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent10
          he00 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent11
          he00 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent20
          he00 he20 (by native_decide)
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
      a • formMul homogenizingLinearForm (variableLinearForm 1) +
      b • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he00 (by native_decide),
        a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02,
        quadraticExponent10]
    · rw [a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [a, quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [b, quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10,
        a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he11 (by native_decide),
        a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10,
        quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he20 (by native_decide),
        a02_coeff_xz, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10,
        quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      c • formMul homogenizingLinearForm (variableLinearForm 1) +
      d • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he00 (by native_decide),
        a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02,
        quadraticExponent11]
    · rw [a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [c, quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [d, quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he10 (by native_decide),
        a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10,
        quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11,
        a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he20 (by native_decide),
        a02_coeff_xy, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent11,
        quadraticExponent20]
  have hq20 : q20 = formMul (variableLinearForm 0) (variableLinearForm 0) +
      e • formMul homogenizingLinearForm (variableLinearForm 1) +
      f • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he00 (by native_decide),
        a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02,
        quadraticExponent20]
    · rw [a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [e, quadraticExponent01, quadraticExponent02, quadraticExponent20]
    · rw [a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [f, quadraticExponent01, quadraticExponent02, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he10 (by native_decide),
        a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10,
        quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he11 (by native_decide),
        a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent11,
        quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_self _ he20,
        a02_coeff_x2, a02_coeff_zy, a02_coeff_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent20]
  exact ⟨q00, q10, q11, q20, a, b, c, d, e, f,
    (D.basis _).2, (D.basis _).2, (D.basis _).2, (D.basis _).2,
    hq00, hq10, hq11, hq20⟩

private def a02CubicMonomialY3 : Form 3 :=
  formMul (formMul (variableLinearForm 1) (variableLinearForm 1))
    (variableLinearForm 1)

private def a02CubicMonomialZY2 : Form 3 :=
  formMul (formMul (variableLinearForm 1) (variableLinearForm 1))
    homogenizingLinearForm

private theorem a02_boundedExponentFinsupp_injective {k : ℕ} :
    Function.Injective
      (boundedExponentFinsupp : BoundedExponentPair k → Fin 2 →₀ ℕ) := by
  intro s t hst
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrArg (fun u : Fin 2 →₀ ℕ ↦ u i) hst
  simpa only [boundedExponentFinsupp_apply] using hi

private theorem a02_boundedExponentFinsupp_cubic02 :
    boundedExponentFinsupp cubicExponent02 = Finsupp.single 1 2 := by
  ext i
  fin_cases i <;> simp [cubicExponent02]

private theorem a02_boundedExponentFinsupp_cubic03 :
    boundedExponentFinsupp cubicExponent03 = Finsupp.single 1 3 := by
  ext i
  fin_cases i <;> simp [cubicExponent03]

@[simp] private theorem a02_coeff_cubicMonomialZY2 (s : CubicExponent) :
    a02CubicMonomialZY2.1.coeff (boundedExponentFinsupp s) =
      if s = cubicExponent02 then 1 else 0 := by
  have hm : a02CubicMonomialZY2.1 =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) 1 := by
    simp [a02CubicMonomialZY2, formMul, homogenizingLinearForm,
      variableLinearForm, ← MvPolynomial.X_pow_eq_monomial]
    ring
  rw [hm, MvPolynomial.coeff_monomial]
  by_cases hs : s = cubicExponent02
  · subst s
    rw [a02_boundedExponentFinsupp_cubic02]
    simp
  · have hne : boundedExponentFinsupp s ≠ Finsupp.single 1 2 := by
      intro h
      apply hs
      apply a02_boundedExponentFinsupp_injective
      rw [h, a02_boundedExponentFinsupp_cubic02]
    simp [hs, hne.symm]

@[simp] private theorem a02_coeff_cubicMonomialY3 (s : CubicExponent) :
    a02CubicMonomialY3.1.coeff (boundedExponentFinsupp s) =
      if s = cubicExponent03 then 1 else 0 := by
  have hm : a02CubicMonomialY3.1 =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 3) 1 := by
    simp [a02CubicMonomialY3, formMul, variableLinearForm,
      ← MvPolynomial.X_pow_eq_monomial]
    ring
  rw [hm, MvPolynomial.coeff_monomial]
  by_cases hs : s = cubicExponent03
  · subst s
    rw [a02_boundedExponentFinsupp_cubic03]
    simp
  · have hne : boundedExponentFinsupp s ≠ Finsupp.single 1 3 := by
      intro h
      apply hs
      apply a02_boundedExponentFinsupp_injective
      rw [h, a02_boundedExponentFinsupp_cubic03]
    simp [hs, hne.symm]

/-- The sole remaining `4,8` chart.  Its two reduced S-polynomials are
supported only on the missing monomials `zy²,y³`; equality of the honest
shadow therefore forces the four coefficient identities giving the common
linear factor `x + a y + c z`. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA02
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA02)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  obtain ⟨q00, q10, q11, q20, a, b, c, d, e, f,
    hq00mem, hq10mem, hq11mem, hq20mem,
    hq00, hq10, hq11, hq20⟩ := D.exists_shapeA02_normalRows hshape
  have hcard : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card := by
    rw [hprod, hshape]
    native_decide
  let F₁ : Form 3 :=
    (a - d) • a02CubicMonomialZY2 + b • a02CubicMonomialY3
  have hF₁mem : F₁ ∈
      submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hrel : F₁ =
        formMul q10 (variableLinearForm 1) -
          formMul q11 homogenizingLinearForm +
          c • formMul q00 (variableLinearForm 1) := by
      rw [hq00, hq10, hq11]
      apply Subtype.ext
      simp [F₁, a02CubicMonomialZY2, a02CubicMonomialY3,
        formMul, homogenizingLinearForm, variableLinearForm,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hrel]
    exact Submodule.add_mem _
      (Submodule.sub_mem _
        (formMul_mem_submoduleProduct hq10mem (by simp))
        (formMul_mem_submoduleProduct hq11mem (by simp)))
      (Submodule.smul_mem _ c
        (formMul_mem_submoduleProduct hq00mem (by simp)))
  have hF₁zero : F₁ = 0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF₁mem
    intro t ht
    rw [hshape] at ht
    have ht02 : t ≠ cubicExponent02 := by
      intro h
      subst t
      have : cubicExponent02 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA02 := by
        native_decide
      exact this ht
    have ht03 : t ≠ cubicExponent03 := by
      intro h
      subst t
      have : cubicExponent03 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA02 := by
        native_decide
      exact this ht
    simp [F₁, ht02, ht03]
  have hb : b = 0 := by
    have hcoeff := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent03))
      (congrArg Subtype.val hF₁zero)
    have hne : cubicExponent03 ≠ cubicExponent02 := by native_decide
    simp [F₁, hne] at hcoeff
    exact hcoeff
  have hd : d = a := by
    have hcoeff := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent02))
      (congrArg Subtype.val hF₁zero)
    have hne : cubicExponent02 ≠ cubicExponent03 := by native_decide
    simp [F₁, hne] at hcoeff
    linarith
  let F₂ : Form 3 :=
    (-(e + 2 * a * c)) • a02CubicMonomialZY2 +
      (-(f + a * a)) • a02CubicMonomialY3
  have hF₂mem : F₂ ∈
      submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hrel : F₂ =
        formMul q11 (variableLinearForm 0) -
          formMul q20 (variableLinearForm 1) -
          c • formMul q10 (variableLinearForm 1) -
          a • formMul q11 (variableLinearForm 1) := by
      rw [hq10, hq11, hq20, hb, hd]
      apply Subtype.ext
      simp [F₂, a02CubicMonomialZY2, a02CubicMonomialY3,
        formMul, homogenizingLinearForm, variableLinearForm,
        MvPolynomial.smul_eq_C_mul]
      simp only [map_ofNat]
      ring
    rw [hrel]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _
        (Submodule.sub_mem _
          (formMul_mem_submoduleProduct hq11mem (by simp))
          (formMul_mem_submoduleProduct hq20mem (by simp)))
        (Submodule.smul_mem _ c
          (formMul_mem_submoduleProduct hq10mem (by simp))))
      (Submodule.smul_mem _ a
        (formMul_mem_submoduleProduct hq11mem (by simp)))
  have hF₂zero : F₂ = 0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF₂mem
    intro t ht
    rw [hshape] at ht
    have ht02 : t ≠ cubicExponent02 := by
      intro h
      subst t
      have : cubicExponent02 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA02 := by
        native_decide
      exact this ht
    have ht03 : t ≠ cubicExponent03 := by
      intro h
      subst t
      have : cubicExponent03 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA02 := by
        native_decide
      exact this ht
    simp [F₂, ht02, ht03]
  have he : e = -(2 * a * c) := by
    have hcoeff := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent02))
      (congrArg Subtype.val hF₂zero)
    have hne : cubicExponent02 ≠ cubicExponent03 := by native_decide
    simp [F₂, hne] at hcoeff
    linarith
  have hf : f = -(a * a) := by
    have hcoeff := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent03))
      (congrArg Subtype.val hF₂zero)
    have hne : cubicExponent03 ≠ cubicExponent02 := by native_decide
    simp [F₂, hne] at hcoeff
    linarith
  let n : Form 1 :=
    variableLinearForm 0 + a • variableLinearForm 1 +
      c • homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hcoeff := Fintype.linearIndependent_iff.mp
      standardLinearFrame_linearIndependent ![c, 1, a] (by
        simpa [n, Fin.sum_univ_three, add_comm, add_left_comm, add_assoc]
          using hn)
    have hx := hcoeff (1 : Fin 3)
    simp at hx
  · apply linearFactorQuadrics_le_of_basis_products_mem V
      homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1)
      n standardLinearFrame_linearIndependent
    · have hmem := V.add_mem hq10mem (V.smul_mem c hq00mem)
      rw [hq00, hq10, hb] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have hmem := V.add_mem
          (V.add_mem hq20mem (V.smul_mem a hq11mem))
          (V.smul_mem c hq10mem)
      rw [hq10, hq11, hq20, hb, hd, he, hf] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      simp only [map_ofNat]
      ring
    · have hmem : q11 ∈ V := hq11mem
      rw [hq11, hd] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring

/-- Unconditional packaged form of the last `A02` chart. -/
theorem hasQuadraticFourEightShapeA02LinearFactorBlock :
    HasQuadraticFourEightShapeA02LinearFactorBlock := by
  intro V D hshape hprod
  exact D.hasLinearFactorBlock_of_shapeA02 hshape hprod

end TernarySextic
