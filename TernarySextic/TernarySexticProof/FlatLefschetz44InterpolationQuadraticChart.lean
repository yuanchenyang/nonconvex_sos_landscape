import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationExceptionalNormalChart
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Quadratic coordinates associated to a basis `n,x,y` of ternary
linear forms.  These lemmas identify the unique binary quadratic relation
at a nonreal residue and decompose every vanishing quadric into its
transverse coefficient plus a multiple of the real kernel line `n`. -/

section QuadraticBasis

/-- The six symmetric products of an ordered basis of ternary linear
forms. -/
def exceptionalChartQuadraticBasis (n x y : Form 1) : Fin 6 → Form 2 :=
  ![formMul n n, formMul n x, formMul n y,
    formMul x x, formMul x y, formMul y y]

private theorem chartLinearProduct_mem_quadraticSpan
    (n x y : Form 1) (i j : Fin 3) :
    formMul ((![n, x, y] : Fin 3 → Form 1) i)
        ((![n, x, y] : Fin 3 → Form 1) j) ∈
      Submodule.span ℝ (Set.range (exceptionalChartQuadraticBasis n x y)) := by
  fin_cases i <;> fin_cases j
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · refine Submodule.subset_span ⟨1, ?_⟩
    apply Subtype.ext
    simpa [exceptionalChartQuadraticBasis] using (formMul_comm x n).symm
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · refine Submodule.subset_span ⟨2, ?_⟩
    apply Subtype.ext
    simpa [exceptionalChartQuadraticBasis] using (formMul_comm y n).symm
  · refine Submodule.subset_span ⟨4, ?_⟩
    apply Subtype.ext
    simpa [exceptionalChartQuadraticBasis] using (formMul_comm y x).symm
  · exact Submodule.subset_span ⟨5, rfl⟩

private theorem formMul_mem_quadraticSpan_of_mem_chartLinearSpan
    (n x y : Form 1) {f g : Form 1}
    (hf : f ∈ Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1)))
    (hg : g ∈ Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1))) :
    formMul f g ∈
      Submodule.span ℝ (Set.range (exceptionalChartQuadraticBasis n x y)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨j, rfl⟩ := hg
          exact chartLinearProduct_mem_quadraticSpan n x y i j
      | zero => simp
      | add g g' _hg _hg' hmem hmem' =>
          rw [formMul_add_right]
          exact Submodule.add_mem _ hmem hmem'
      | smul r g _hg hmem =>
          rw [formMul_smul_right]
          exact Submodule.smul_mem _ r hmem
  | zero => simp
  | add f f' _hf _hf' hmem hmem' =>
      rw [formMul_add_left]
      exact Submodule.add_mem _ hmem hmem'
  | smul r f _hf hmem =>
      rw [formMul_smul_left]
      exact Submodule.smul_mem _ r hmem

/-- Products of a basis `n,x,y` give a basis of ternary quadrics. -/
theorem exceptionalChartQuadraticBasis_linearIndependent
    (n x y : Form 1)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    LinearIndependent ℝ (exceptionalChartQuadraticBasis n x y) := by
  have hlinearTop : Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hlin.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hprodLe : submoduleProduct
      (Submodule.span ℝ (Set.range (![n, x, y] : Fin 3 → Form 1)))
      (Submodule.span ℝ (Set.range (![n, x, y] : Fin 3 → Form 1))) ≤
      Submodule.span ℝ
        (Set.range (exceptionalChartQuadraticBasis n x y)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨fg, rfl⟩
    exact formMul_mem_quadraticSpan_of_mem_chartLinearSpan
      n x y fg.1.2 fg.2.2
  have htopLe : (⊤ : Submodule ℝ (Form 2)) ≤
      Submodule.span ℝ
        (Set.range (exceptionalChartQuadraticBasis n x y)) := by
    rw [hlinearTop, submoduleProduct_top_linears_eq_top] at hprodLe
    exact hprodLe
  apply linearIndependent_of_top_le_span_of_card_eq_finrank htopLe
  simp [finrank_form_two]

end QuadraticBasis

section NonrealBinaryRelation

/-- A genuinely nonreal scalar in a two-dimensional real field satisfies
a unique monic real quadratic relation. -/
theorem exists_real_quadratic_relation_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 2)
    (theta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K)) :
    ∃ A B : ℝ,
      theta ^ 2 = algebraMap ℝ K A * theta + algebraMap ℝ K B := by
  have hthetaFamily : LinearIndependent ℝ
      (![theta, 1] : Fin 2 → K) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heq : algebraMap ℝ K (c 0) * theta =
        algebraMap ℝ K (-c 1) := by
      have hsum : algebraMap ℝ K (c 0) * theta +
          algebraMap ℝ K (c 1) = 0 := by
        simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
      simpa using eq_neg_of_add_eq_zero_left hsum
    obtain ⟨hc₀, hc₁⟩ :=
      real_mul_nonreal_eq_real_forces_zero htheta heq
    have hc₁' : c 1 = 0 := by simpa using hc₁
    fin_cases i
    · exact hc₀
    · exact hc₁'
  have hspan : Submodule.span ℝ
      (Set.range (![theta, 1] : Fin 2 → K)) = ⊤ := by
    apply hthetaFamily.span_eq_top_of_card_eq_finrank
    simpa using hK.symm
  have hmem : theta ^ 2 ∈ Submodule.span ℝ
      (Set.range (![theta, 1] : Fin 2 → K)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hmem
  refine ⟨c 0, c 1, ?_⟩
  have := hc.symm
  simpa [Fin.sum_univ_two, Algebra.smul_def] using this

/-- The binary relation determined by a nonreal residue evaluates to
zero at the compatible quadratic evaluation. -/
theorem exceptionalChartBinaryQuadric_mem_ker
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (A B : ℝ) (x y : Form 1)
    (theta eta : K)
    (hx : rho₁ x = theta * eta) (hy : rho₁ y = eta)
    (hrel : theta ^ 2 =
      algebraMap ℝ K A * theta + algebraMap ℝ K B) :
    exceptionalChartBinaryQuadric A B x y ∈ LinearMap.ker rho₂ := by
  rw [LinearMap.mem_ker]
  simp only [exceptionalChartBinaryQuadric, map_sub, map_smul,
    hmul, hx, hy, Algebra.smul_def]
  have hzero : theta ^ 2 - algebraMap ℝ K A * theta -
      algebraMap ℝ K B = 0 := by
    rw [hrel]
    ring
  linear_combination eta ^ 2 * hzero

/-- The binary chart relation is not divisible by the kernel coordinate
`n`.  This is a coefficient consequence of the six-product basis. -/
theorem exceptionalChartBinaryQuadric_not_mem_linearFactorQuadrics
    (A B : ℝ) (n x y : Form 1)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    exceptionalChartBinaryQuadric A B x y ∉ linearFactorQuadrics n := by
  intro hmem
  obtain ⟨l, hl⟩ := hmem
  have hlinearTop : Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hlin.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hlMem : l ∈ Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1)) := by
    rw [hlinearTop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hlMem
  let d : Fin 6 → ℝ := ![-c 0, -c 1, -c 2, 1, -A, -B]
  have hd : ∑ i : Fin 6,
      d i • exceptionalChartQuadraticBasis n x y i = 0 := by
    apply Subtype.ext
    have hlValue := congrArg Subtype.val hl
    have hcValue := congrArg Subtype.val hc
    change (formMul n l).1 =
      (exceptionalChartBinaryQuadric A B x y).1 at hlValue
    simp [d, exceptionalChartQuadraticBasis,
      exceptionalChartBinaryQuadric, Fin.sum_univ_succ,
      formMul, MvPolynomial.smul_eq_C_mul] at *
    linear_combination -hlValue - (n.1 * hcValue)
  have hquadLI := exceptionalChartQuadraticBasis_linearIndependent n x y hlin
  rw [Fintype.linearIndependent_iff] at hquadLI
  have hone := hquadLI d hd 3
  simp [d] at hone

end NonrealBinaryRelation

section TransverseDecomposition

/-- A nonzero class in the one-dimensional quotient of vanishing
quadrics by the `n`-divisible quadrics generates that quotient. -/
theorem exists_transverse_decomposition
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (n : Form 1) (hn : n ≠ 0) (hnKer : rho₁ n = 0)
    (g : Form 2) (hgKer : g ∈ LinearMap.ker rho₂)
    (hgTransverse : g ∉ linearFactorQuadrics n)
    (q : Form 2) (hqKer : q ∈ LinearMap.ker rho₂) :
    ∃ r : ℝ, ∃ l : Form 1,
      q = r • g + formMul n l := by
  let D : Submodule ℝ (LinearMap.ker rho₂) :=
    (linearFactorQuadrics n).comap (LinearMap.ker rho₂).subtype
  let g' : LinearMap.ker rho₂ := ⟨g, hgKer⟩
  have hgD : g' ∉ D := hgTransverse
  have hquotient : Module.finrank ℝ
      ((LinearMap.ker rho₂) ⧸ D) = 1 := by
    exact finrank_quotient_ker_formTwo_by_linearFactor_eq_one
      rho₁ rho₂ hmul hrho₂ hK hn hnKer
  have hsup : D ⊔ ℝ ∙ g' = ⊤ :=
    (Submodule.sup_span_singleton_eq_top_iff hgD).2 hquotient
  have hqTop : (⟨q, hqKer⟩ : LinearMap.ker rho₂) ∈ D ⊔ ℝ ∙ g' := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨d, hdD, cg, hcg, hsum⟩ := Submodule.mem_sup.mp hqTop
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcg
  have hdFactor : (d : Form 2) ∈ linearFactorQuadrics n := hdD
  obtain ⟨l, hl⟩ := hdFactor
  refine ⟨r, l, ?_⟩
  have hsumValue := congrArg Subtype.val hsum
  have hrValue := congrArg Subtype.val hr
  calc
    q = (d : Form 2) + (cg : Form 2) := hsumValue.symm
    _ = formMul n l + r • g := by
      rw [← hl, ← hrValue]
      rfl
    _ = r • g + formMul n l := add_comm _ _

/-- Simultaneous transverse decomposition for a quadratic pair. -/
theorem exists_quadraticPair_exceptionalChart_decomposition
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (n : Form 1) (hn : n ≠ 0) (hnKer : rho₁ n = 0)
    (A B : ℝ) (x y : Form 1)
    (hgKer : exceptionalChartBinaryQuadric A B x y ∈
      LinearMap.ker rho₂)
    (hgTransverse : exceptionalChartBinaryQuadric A B x y ∉
      linearFactorQuadrics n)
    (q : Fin 2 → Form 2)
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂) :
    ∃ r₀ r₁ : ℝ, ∃ l₀ l₁ : Form 1,
      q 0 = r₀ • exceptionalChartBinaryQuadric A B x y + formMul n l₀ ∧
      q 1 = r₁ • exceptionalChartBinaryQuadric A B x y + formMul n l₁ := by
  obtain ⟨r₀, l₀, h₀⟩ := exists_transverse_decomposition
    rho₁ rho₂ hmul hrho₂ hK n hn hnKer
      (exceptionalChartBinaryQuadric A B x y) hgKer hgTransverse
      (q 0) (hqKer 0)
  obtain ⟨r₁, l₁, h₁⟩ := exists_transverse_decomposition
    rho₁ rho₂ hmul hrho₂ hK n hn hnKer
      (exceptionalChartBinaryQuadric A B x y) hgKer hgTransverse
      (q 1) (hqKer 1)
  exact ⟨r₀, r₁, l₀, l₁, h₀, h₁⟩

end TransverseDecomposition

end TernarySextic
