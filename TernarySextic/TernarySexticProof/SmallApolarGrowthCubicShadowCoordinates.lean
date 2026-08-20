import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowEqualityLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Explicit finite coordinates for the coefficient calculation in the two
minimal cubic-shadow equality cases. -/

/-- Forget the bounds in a visible exponent pair. -/
def boundedExponentFinsupp {d : ℕ}
    (e : BoundedExponentPair d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (e.1 i).val)

@[simp] theorem boundedExponentFinsupp_apply
    {d : ℕ} (e : BoundedExponentPair d) (i : Fin 2) :
    boundedExponentFinsupp e i = (e.1 i).val := by
  simp [boundedExponentFinsupp]

theorem boundedExponentFinsupp_sum
    {d : ℕ} (e : BoundedExponentPair d) :
    (boundedExponentFinsupp e).sum (fun _ n ↦ n) =
      (e.1 0).val + (e.1 1).val := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · intro i
    simp

theorem boundedExponentFinsupp_ofFinsupp
    (d : ℕ) (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ d) :
    boundedExponentFinsupp (boundedExponentPairOfFinsupp d s hs) = s := by
  ext i
  fin_cases i <;>
    simp [boundedExponentFinsupp, boundedExponentPairOfFinsupp]

theorem boundedExponentFinsupp_homogenizingSuccessor
    (e : CubicExponent) :
    boundedExponentFinsupp (cubicExponentHomogenizingSuccessor e) =
      boundedExponentFinsupp e := by
  ext i
  simp [boundedExponentFinsupp, cubicExponentHomogenizingSuccessor]

theorem boundedExponentFinsupp_variableSuccessor
    (e : CubicExponent) (j : Fin 2) :
    boundedExponentFinsupp (cubicExponentVariableSuccessor e j) =
      boundedExponentFinsupp e + Finsupp.single j 1 := by
  ext i
  fin_cases i <;> fin_cases j <;>
    simp [boundedExponentFinsupp, cubicExponentVariableSuccessor]

theorem boundedExponentFinsupp_lex_lt_of_first
    {d e : ℕ} (a : BoundedExponentPair d) (b : BoundedExponentPair e)
    (hfirst : (a.1 0).val < (b.1 0).val) :
    boundedExponentFinsupp a ≺[MonomialOrder.lex]
      boundedExponentFinsupp b := by
  rw [MonomialOrder.lex_lt_iff]
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    exact (Fin.not_lt_zero j hj).elim
  · simpa using hfirst

theorem boundedExponentFinsupp_lex_lt_of_second
    {d e : ℕ} (a : BoundedExponentPair d) (b : BoundedExponentPair e)
    (hfirst : (a.1 0).val = (b.1 0).val)
    (hsecond : (a.1 1).val < (b.1 1).val) :
    boundedExponentFinsupp a ≺[MonomialOrder.lex]
      boundedExponentFinsupp b := by
  rw [MonomialOrder.lex_lt_iff]
  refine ⟨1, ?_, ?_⟩
  · intro j hj
    have hjzero : j = 0 := by omega
    subst j
    simpa using hfirst
  · simpa using hsecond

/-- Coefficients at the bounded visible exponent pairs determine a tagged
form. -/
theorem form_ext_of_bounded_coeff
    {d : ℕ} (f g : Form d)
    (hcoeff : ∀ e : BoundedExponentPair d,
      f.1.coeff (boundedExponentFinsupp e) =
        g.1.coeff (boundedExponentFinsupp e)) :
    f = g := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro s
  by_cases hs : s.sum (fun _ e ↦ e) ≤ d
  · let e := boundedExponentPairOfFinsupp d s hs
    rw [← boundedExponentFinsupp_ofFinsupp d s hs]
    exact hcoeff e
  · have hfzero : f.1.coeff s = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hs ((MvPolynomial.le_totalDegree hmem).trans f.2)
    have hgzero : g.1.coeff s = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hs ((MvPolynomial.le_totalDegree hmem).trans g.2)
    rw [hfzero, hgzero]

/-- A tagged cubic has visible degree at most two once all coefficients of
visible degree three vanish. -/
theorem cubic_totalDegree_le_two_of_degree_three_coeff_zero
    (f : Form 3)
    (hcoeff : ∀ s : Fin 2 →₀ ℕ,
      s.sum (fun _ e ↦ e) = 3 → f.1.coeff s = 0) :
    f.1.totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  have hleThree : s.sum (fun _ e ↦ e) ≤ 3 :=
    (MvPolynomial.le_totalDegree hs).trans f.2
  by_contra hnot
  have heq : s.sum (fun _ e ↦ e) = 3 := by omega
  exact (MvPolynomial.mem_support_iff.mp hs) (hcoeff s heq)

/-- Multiplication by the hidden homogeneous coordinate does not change
the visible polynomial or its coefficients. -/
@[simp] theorem coeff_formMul_homogenizing
    {d : ℕ} (f : Form d) (s : Fin 2 →₀ ℕ) :
    (formMul f homogenizingLinearForm).1.coeff s = f.1.coeff s := by
  simp [formMul, homogenizingLinearForm]

/-- Multiplication by a visible coordinate shifts that coordinate in the
coefficient index. -/
theorem coeff_formMul_variable
    {d : ℕ} (f : Form d) (j : Fin 2) (s : Fin 2 →₀ ℕ) :
    (formMul f (variableLinearForm j)).1.coeff s =
      if j ∈ s.support then
        f.1.coeff (s - Finsupp.single j 1)
      else 0 := by
  simpa [formMul, variableLinearForm] using
    (MvPolynomial.coeff_mul_X' s j f.1)

@[simp] theorem coeff_formMul_variable_at_successor
    (f : Form 3) (e : CubicExponent) (j : Fin 2) :
    (formMul f (variableLinearForm j)).1.coeff
        (boundedExponentFinsupp
          (cubicExponentVariableSuccessor e j)) =
      f.1.coeff (boundedExponentFinsupp e) := by
  rw [boundedExponentFinsupp_variableSuccessor]
  exact MvPolynomial.coeff_mul_X _ _ _

theorem coeff_formMul_variable_at_bounded
    {d : ℕ} (f : Form 3) (target : BoundedExponentPair d)
    (source : CubicExponent) (j : Fin 2)
    (hshift : ∀ i : Fin 2,
      (target.1 i).val = (source.1 i).val + if i = j then 1 else 0) :
    (formMul f (variableLinearForm j)).1.coeff
        (boundedExponentFinsupp target) =
      f.1.coeff (boundedExponentFinsupp source) := by
  have heq : boundedExponentFinsupp target =
      boundedExponentFinsupp
        (cubicExponentVariableSuccessor source j) := by
    ext i
    rw [boundedExponentFinsupp_apply, boundedExponentFinsupp_apply,
      hshift i]
    rfl
  rw [heq]
  exact coeff_formMul_variable_at_successor f source j

theorem coeff_formMul_variable_eq_zero_of_coordinate_zero
    {d : ℕ} (f : Form d) (j : Fin 2) (s : Fin 2 →₀ ℕ)
    (hs : s j = 0) :
    (formMul f (variableLinearForm j)).1.coeff s = 0 := by
  rw [coeff_formMul_variable]
  simp [Finsupp.mem_support_iff, hs]

def cubicExponent00 : CubicExponent := ⟨![0, 0], by decide⟩
def cubicExponent01 : CubicExponent := ⟨![0, 1], by decide⟩
def cubicExponent02 : CubicExponent := ⟨![0, 2], by decide⟩
def cubicExponent03 : CubicExponent := ⟨![0, 3], by decide⟩
def cubicExponent10 : CubicExponent := ⟨![1, 0], by decide⟩
def cubicExponent11 : CubicExponent := ⟨![1, 1], by decide⟩
def cubicExponent12 : CubicExponent := ⟨![1, 2], by decide⟩
def cubicExponent20 : CubicExponent := ⟨![2, 0], by decide⟩
def cubicExponent21 : CubicExponent := ⟨![2, 1], by decide⟩
def cubicExponent30 : CubicExponent := ⟨![3, 0], by decide⟩

theorem cubicExponent_cases : ∀ e : CubicExponent,
    e = cubicExponent00 ∨ e = cubicExponent01 ∨
      e = cubicExponent02 ∨ e = cubicExponent03 ∨
      e = cubicExponent10 ∨ e = cubicExponent11 ∨
      e = cubicExponent12 ∨ e = cubicExponent20 ∨
      e = cubicExponent21 ∨ e = cubicExponent30 := by
  native_decide

theorem cubicExponent00_mem_homogenizingTriangle :
    cubicExponent00 ∈ cubicExponentHomogenizingTriangle := by native_decide
theorem cubicExponent01_mem_homogenizingTriangle :
    cubicExponent01 ∈ cubicExponentHomogenizingTriangle := by native_decide
theorem cubicExponent02_mem_homogenizingTriangle :
    cubicExponent02 ∈ cubicExponentHomogenizingTriangle := by native_decide
theorem cubicExponent10_mem_homogenizingTriangle :
    cubicExponent10 ∈ cubicExponentHomogenizingTriangle := by native_decide
theorem cubicExponent11_mem_homogenizingTriangle :
    cubicExponent11 ∈ cubicExponentHomogenizingTriangle := by native_decide
theorem cubicExponent20_mem_homogenizingTriangle :
    cubicExponent20 ∈ cubicExponentHomogenizingTriangle := by native_decide

/-- Every exponent in the reduced leading set occurs at a basis index. -/
theorem ReducedCubicShadowData.exists_basisIndexOfExponent
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) :
    ∃ i : D.index,
      cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e := by
  have heImage : e ∈ Finset.univ.image (fun i ↦
      cubicLeadingExponentTotal ((D.basis i).1 : Form 3)) := by
    rw [← D.exponentSet_eq]
    exact he
  obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp heImage
  exact ⟨i, hie⟩

/-- Select the reduced basis vector with a specified leading exponent. -/
def ReducedCubicShadowData.basisIndexOfExponent
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) : D.index :=
  Classical.choose (D.exists_basisIndexOfExponent e he)

theorem ReducedCubicShadowData.basisIndexOfExponent_spec
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) :
    cubicLeadingExponentTotal
        ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3) = e := by
  exact Classical.choose_spec (D.exists_basisIndexOfExponent e he)

theorem ReducedCubicShadowData.lexDegree_basisIndexOfExponent
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) :
    MonomialOrder.lex.degree
        ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1 =
      boundedExponentFinsupp e := by
  apply Finsupp.ext
  intro i
  have hspec := congrArg (fun s : CubicExponent ↦ (s.1 i).val)
    (D.basisIndexOfExponent_spec e he)
  rw [cubicLeadingExponentTotal_eq _
    (D.basis_ne (D.basisIndexOfExponent e he))] at hspec
  simpa [cubicLeadingExponent_val] using hspec

theorem ReducedCubicShadowData.coeff_basisIndexOfExponent_self
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1.coeff
        (boundedExponentFinsupp e) = 1 := by
  have h := D.reduced (D.basisIndexOfExponent e he)
    (D.basisIndexOfExponent e he)
  rw [D.lexDegree_basisIndexOfExponent e he] at h
  simpa using h

theorem ReducedCubicShadowData.coeff_basisIndexOfExponent_of_ne
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e e' : CubicExponent)
    (he : e ∈ D.exponentSet) (he' : e' ∈ D.exponentSet)
    (hene : e ≠ e') :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1.coeff
        (boundedExponentFinsupp e') = 0 := by
  have hindex : D.basisIndexOfExponent e he ≠
      D.basisIndexOfExponent e' he' := by
    intro hij
    apply hene
    rw [← D.basisIndexOfExponent_spec e he,
      ← D.basisIndexOfExponent_spec e' he', hij]
  have h := D.reduced (D.basisIndexOfExponent e he)
    (D.basisIndexOfExponent e' he')
  rw [D.lexDegree_basisIndexOfExponent e' he'] at h
  simpa [Pi.single_apply, hindex] using h

theorem ReducedCubicShadowData.coeff_basisIndexOfExponent_of_lt
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e e' : CubicExponent)
    (he : e ∈ D.exponentSet)
    (hlt : boundedExponentFinsupp e ≺[MonomialOrder.lex]
      boundedExponentFinsupp e') :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1.coeff
        (boundedExponentFinsupp e') = 0 := by
  have hlt' : MonomialOrder.lex.degree
        ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1
      ≺[MonomialOrder.lex] boundedExponentFinsupp e' := by
    rw [D.lexDegree_basisIndexOfExponent e he]
    exact hlt
  exact MonomialOrder.lex.coeff_eq_zero_of_lt hlt'

/-- It is enough to check the ten bounded cubic coefficient indices when
using hidden-coordinate injectivity on the minimal quartic product space. -/
theorem ReducedCubicShadowData.eq_zero_of_homogenizing_bounded_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : CubicExponent,
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_homogenizing_coeff_zero hshape hcard hfP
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

end TernarySextic
