import TernarySextic.TernarySexticProof.Apolar
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Linear spans of products of degree-tagged form spaces. -/

/-- The subspace spanned by all products `h * k` with `h ∈ H` and
`k ∈ K`. -/
def submoduleProduct {a b : ℕ}
    (H : Submodule ℝ (Form a)) (K : Submodule ℝ (Form b)) :
    Submodule ℝ (Form (a + b)) :=
  Submodule.span ℝ
    (Set.range fun x : H × K ↦ formMul (x.1 : Form a) (x.2 : Form b))

theorem mem_submoduleProduct_iff_exists_finsupp
    {a b : ℕ} {H : Submodule ℝ (Form a)} {K : Submodule ℝ (Form b)}
    {f : Form (a + b)} :
    f ∈ submoduleProduct H K ↔
      ∃ c : (H × K) →₀ ℝ,
        c.sum (fun x r ↦ r • formMul (x.1 : Form a) (x.2 : Form b)) = f := by
  exact Finsupp.mem_span_range_iff_exists_finsupp

theorem formMul_mem_submoduleProduct
    {a b : ℕ} {H : Submodule ℝ (Form a)} {K : Submodule ℝ (Form b)}
    {f : Form a} (hf : f ∈ H) {g : Form b} (hg : g ∈ K) :
    formMul f g ∈ submoduleProduct H K := by
  exact Submodule.subset_span ⟨(⟨f, hf⟩, ⟨g, hg⟩), rfl⟩

theorem submoduleProduct_mono
    {a b : ℕ}
    {H H' : Submodule ℝ (Form a)} {K K' : Submodule ℝ (Form b)}
    (hH : H ≤ H') (hK : K ≤ K') :
    submoduleProduct H K ≤ submoduleProduct H' K' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(⟨x.1, hH x.1.2⟩, ⟨x.2, hK x.2.2⟩), rfl⟩

@[simp] theorem submoduleProduct_bot_left
    {a b : ℕ} (K : Submodule ℝ (Form b)) :
    submoduleProduct (⊥ : Submodule ℝ (Form a)) K = ⊥ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : (x.1 : Form a) = 0 := x.1.2
    simp [hx]
  · exact bot_le

@[simp] theorem submoduleProduct_bot_right
    {a b : ℕ} (H : Submodule ℝ (Form a)) :
    submoduleProduct H (⊥ : Submodule ℝ (Form b)) = ⊥ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : (x.2 : Form b) = 0 := x.2.2
    simp [hx]
  · exact bot_le

/-- Multiplication by a nonzero tagged form is injective. -/
theorem formMulLeft_injective
    {a b : ℕ} {f : Form a} (hf : f ≠ 0) :
    Function.Injective (formMulLeft (b := b) f) := by
  intro g h hgh
  apply Subtype.ext
  have hval := congrArg Subtype.val hgh
  apply mul_left_cancel₀
  · intro hfval
    apply hf
    exact Subtype.ext hfval
  · exact hval

/-- Right-handed version of multiplication injectivity. -/
theorem formMulRight_injective
    {a b : ℕ} {g : Form b} (hg : g ≠ 0) :
    Function.Injective (formMulRight (a := a) g) := by
  intro f h hfh
  apply Subtype.ext
  have hval := congrArg Subtype.val hfh
  apply mul_right_cancel₀
  · intro hgval
    apply hg
    exact Subtype.ext hgval
  · exact hval

theorem finrank_range_formMulLeft
    {a b : ℕ} {f : Form a} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.range (formMulLeft (b := b) f)) =
      Module.finrank ℝ (Form b) := by
  exact LinearMap.finrank_range_of_inj (formMulLeft_injective hf)

/-- Coefficient map for a finite family of left factors. -/
def indexedFormMulMap {a b : ℕ} {n : ℕ}
    (q : Fin n → Form a) :
    (Fin n → Form b) →ₗ[ℝ] Form (a + b) where
  toFun v := ∑ i : Fin n, formMul (q i) (v i)
  map_add' := by
    intro v w
    simp [Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp [← Finset.smul_sum]

@[simp] theorem indexedFormMulMap_apply
    {a b n : ℕ} (q : Fin n → Form a) (v : Fin n → Form b) :
    indexedFormMulMap q v = ∑ i : Fin n, formMul (q i) (v i) := rfl

theorem range_indexedFormMulMap_le_submoduleProduct
    {a b n : ℕ} (q : Fin n → Form a) :
    LinearMap.range (indexedFormMulMap (b := b) q) ≤
      submoduleProduct (Submodule.span ℝ (Set.range q)) ⊤ := by
  rintro _ ⟨v, rfl⟩
  rw [indexedFormMulMap_apply]
  exact Submodule.sum_mem _ fun i _hi ↦
    formMul_mem_submoduleProduct
      (H := Submodule.span ℝ (Set.range q))
      (K := (⊤ : Submodule ℝ (Form b)))
      (Submodule.subset_span ⟨i, rfl⟩) (by simp)

private abbrev ProductExponentSet (d : ℕ) :=
  {s : Fin 2 →₀ ℕ // s.sum (fun _ e ↦ e) ≤ d}

private noncomputable def formMonomialBasis (d : ℕ) :
    Module.Basis (ProductExponentSet d) ℝ (Form d) :=
  (MvPolynomial.basisRestrictSupport ℝ
      {s : Fin 2 →₀ ℕ | s.sum (fun _ e ↦ e) ≤ d}).map
    (LinearEquiv.ofEq _ _ (formSpace_eq_restrictTotalDegree d).symm)

private def exponentPair (m n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 n

@[simp] private theorem exponentPair_zero (m n : ℕ) :
    exponentPair m n 0 = m := by
  simp [exponentPair]

@[simp] private theorem exponentPair_one (m n : ℕ) :
    exponentPair m n 1 = n := by
  simp [exponentPair]

private theorem exponentPair_sum (m n : ℕ) :
    (exponentPair m n).sum (fun _ e ↦ e) = m + n := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · intro i
    simp

private theorem finsupp_fin_two_eq_exponentPair (s : Fin 2 →₀ ℕ) :
    s = exponentPair (s 0) (s 1) := by
  ext i
  fin_cases i <;> simp

private theorem exists_exponent_split
    (aDegree bDegree : ℕ)
    (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ aDegree + bDegree) :
    ∃ a b : Fin 2 →₀ ℕ,
      a + b = s ∧
        a.sum (fun _ e ↦ e) ≤ aDegree ∧
        b.sum (fun _ e ↦ e) ≤ bDegree := by
  have hsum : s 0 + s 1 ≤ aDegree + bDegree := by
    rw [finsupp_fin_two_eq_exponentPair s, exponentPair_sum] at hs
    exact hs
  by_cases h₀ : aDegree ≤ s 0
  · refine ⟨exponentPair aDegree 0,
        exponentPair (s 0 - aDegree) (s 1), ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp
      all_goals omega
    · simp [exponentPair_sum]
    · rw [exponentPair_sum]
      omega
  · have h₀' : s 0 < aDegree := by omega
    by_cases hsmall : s 0 + s 1 ≤ aDegree
    · refine ⟨s, 0, by simp, ?_, by simp⟩
      rw [finsupp_fin_two_eq_exponentPair s, exponentPair_sum]
      exact hsmall
    · refine ⟨exponentPair (s 0) (aDegree - s 0),
          exponentPair 0 (s 1 - (aDegree - s 0)), ?_, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp
        all_goals omega
      · rw [exponentPair_sum]
        omega
      · rw [exponentPair_sum]
        omega

/-- Products of all forms in two fixed degrees span the full space in the
sum degree. -/
theorem submoduleProduct_top_eq_top (a b : ℕ) :
    submoduleProduct (⊤ : Submodule ℝ (Form a))
        (⊤ : Submodule ℝ (Form b)) =
      (⊤ : Submodule ℝ (Form (a + b))) := by
  apply top_unique
  rw [← (formMonomialBasis (a + b)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨u, v, huv, hu, hv⟩ := exists_exponent_split a b s.1 s.2
  let fu : Form a :=
    ⟨MvPolynomial.monomial u 1,
      (MvPolynomial.totalDegree_monomial_le u 1).trans (by simpa using hu)⟩
  let fv : Form b :=
    ⟨MvPolynomial.monomial v 1,
      (MvPolynomial.totalDegree_monomial_le v 1).trans (by simpa using hv)⟩
  have hprod : formMul fu fv = formMonomialBasis (a + b) s := by
    apply Subtype.ext
    simp [fu, fv, formMul, formMonomialBasis,
      MvPolynomial.basisRestrictSupport, huv]
    exact (Finsupp.supportedEquivFinsupp_symm_single
      {w : Fin 2 →₀ ℕ | w.sum (fun _ e ↦ e) ≤ a + b} s (1 : ℝ)).symm
  rw [← hprod]
  exact formMul_mem_submoduleProduct (by simp) (by simp)

/-- Products of two quadratic form spaces span every quartic form. -/
theorem submoduleProduct_top_quadrics_eq_top :
    submoduleProduct (⊤ : Submodule ℝ (Form 2))
        (⊤ : Submodule ℝ (Form 2)) =
      (⊤ : Submodule ℝ (Form 4)) :=
  submoduleProduct_top_eq_top 2 2

/-- Products of linear forms span every quadratic form. -/
theorem submoduleProduct_top_linears_eq_top :
    submoduleProduct (⊤ : Submodule ℝ (Form 1))
        (⊤ : Submodule ℝ (Form 1)) =
      (⊤ : Submodule ℝ (Form 2)) :=
  submoduleProduct_top_eq_top 1 1

/-- Products of linear and quadratic forms span every cubic form. -/
theorem submoduleProduct_top_linear_quadratic_eq_top :
    submoduleProduct (⊤ : Submodule ℝ (Form 1))
        (⊤ : Submodule ℝ (Form 2)) =
      (⊤ : Submodule ℝ (Form 3)) :=
  submoduleProduct_top_eq_top 1 2

private theorem exists_quadratic_complement_vector
    (H : Submodule ℝ (Form 2))
    (hH : Module.finrank ℝ H = 5) :
    ∃ f : Form 2, f ∉ H ∧ H ⊔ ℝ ∙ f = ⊤ := by
  have hHne : H ≠ ⊤ := by
    intro htop
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 2) ↦ Module.finrank ℝ S) htop
    simp [hH, finrank_form_two] at hdim
  obtain ⟨f, _hftop, hf⟩ :=
    SetLike.exists_of_lt ((lt_top_iff_ne_top).2 hHne)
  refine ⟨f, hf, ?_⟩
  let J : Submodule ℝ (Form 2) := H ⊔ ℝ ∙ f
  have hHleJ : H ≤ J := le_sup_left
  have hfJ : f ∈ J := by
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  have hHltJ : H < J := lt_of_le_of_ne hHleJ (by
    intro hEq
    apply hf
    rw [hEq]
    exact hfJ)
  have hdimJgt : 5 < Module.finrank ℝ J := by
    rw [← hH]
    exact Submodule.finrank_lt_finrank_of_lt hHltJ
  have hdimJle : Module.finrank ℝ J ≤ 6 := by
    simpa [finrank_form_two] using J.finrank_le
  have hdimJ : Module.finrank ℝ J = Module.finrank ℝ (Form 2) := by
    rw [finrank_form_two]
    omega
  exact Submodule.eq_top_of_finrank_eq hdimJ

private theorem hyperplane_product_cover
    (H : Submodule ℝ (Form 2)) (f : Form 2)
    (hspan : H ⊔ ℝ ∙ f = ⊤) :
    submoduleProduct H (⊤ : Submodule ℝ (Form 2)) ⊔
        ℝ ∙ formMul f f = ⊤ := by
  let P := submoduleProduct H (⊤ : Submodule ℝ (Form 2))
  let Q := ℝ ∙ formMul f f
  apply top_unique
  rw [← submoduleProduct_top_quadrics_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  have hx : (x.1 : Form 2) ∈ H ⊔ ℝ ∙ f := by rw [hspan]; simp
  have hy : (x.2 : Form 2) ∈ H ⊔ ℝ ∙ f := by rw [hspan]; simp
  obtain ⟨h, hh, af, haf, hxEq⟩ := Submodule.mem_sup.mp hx
  obtain ⟨k, hk, bf, hbf, hyEq⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp haf
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hbf
  have hdecomp :
      formMul (x.1 : Form 2) (x.2 : Form 2) =
        formMul h k + formMul h (b • f) + formMul k (a • f) +
          (a * b) • formMul f f := by
    apply Subtype.ext
    rw [← hxEq, ← hyEq, ← ha, ← hb]
    simp [formMul, MvPolynomial.smul_eq_C_mul]
    ring
  change formMul (x.1 : Form 2) (x.2 : Form 2) ∈ P ⊔ Q
  rw [hdecomp]
  have hhk : formMul h k ∈ P :=
    formMul_mem_submoduleProduct hh (by simp)
  have hhbf : formMul h (b • f) ∈ P :=
    formMul_mem_submoduleProduct hh (by simp)
  have hkaf : formMul k (a • f) ∈ P :=
    formMul_mem_submoduleProduct hk (by simp)
  have hff : (a * b) • formMul f f ∈ Q := by
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact add_mem (add_mem (add_mem
    (Submodule.mem_sup_left hhk) (Submodule.mem_sup_left hhbf))
      (Submodule.mem_sup_left hkaf)) (Submodule.mem_sup_right hff)

/-- A hyperplane of ternary quadrics generates all but at most one quartic
direction after multiplication by all quadrics. -/
theorem finrank_submoduleProduct_hyperplane_quadrics_ge_fourteen
    (H : Submodule ℝ (Form 2))
    (hH : Module.finrank ℝ H = 5) :
    14 ≤ Module.finrank ℝ
      (submoduleProduct H (⊤ : Submodule ℝ (Form 2))) := by
  obtain ⟨f, _hf, hspan⟩ := exists_quadratic_complement_vector H hH
  let P := submoduleProduct H (⊤ : Submodule ℝ (Form 2))
  let Q := ℝ ∙ formMul f f
  have hcover : P ⊔ Q = ⊤ := hyperplane_product_cover H f hspan
  have hdimQ : Module.finrank ℝ Q ≤ 1 := by
    change Module.finrank ℝ (ℝ ∙ formMul f f) ≤ 1
    simpa using
      (finrank_span_le_card ({formMul f f} : Set (Form 4)))
  have hdim := Submodule.finrank_add_le_finrank_add_finrank P Q
  rw [hcover] at hdim
  have htopdim : Module.finrank ℝ (⊤ : Submodule ℝ (Form 4)) = 15 := by
    simpa using finrank_form_four
  rw [htopdim] at hdim
  change 14 ≤ Module.finrank ℝ P
  omega

end TernarySextic
