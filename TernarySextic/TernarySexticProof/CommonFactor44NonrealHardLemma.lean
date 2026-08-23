import TernarySextic.TernarySexticProof.CommonFactor44NonrealSyzygies

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The hard lemma of the nonreal residue count

For the common-factor `(2,2,3)` syzygy data `D`, at a nonreal residue
`K` (with `ker rho₁ = ℝ g`), a nonzero linear form `n` over `K` with
`n · L ⊆ Mκ` (where `L` is the space of linear forms vanishing at the
evaluation point and `Mκ` is the complexification of `D.M`) together
with a real cubic `c'` not divisible by `g` whose complexification lies
in `L · Mκ` forces `dim (M · S₁) ≤ 8`. -/


section RealProductBound

/-- If a nonzero real linear form `n₀` satisfies `n₀ · S₁ ⊆ M` (with
`M` four-dimensional) then `M · S₁` is at most eight-dimensional:
`M = n₀ S₁ ⊕ ℝ m₄`, so `M · S₁ ⊆ n₀ S₂ + m₄ S₁`, and the two pieces
share `n₀ m₄`. -/
theorem CommonFactor44SyzygyData.finrank_product_le_eight_of_linearFactor_le
    (D : CommonFactor44SyzygyData) {n₀ : Form 1} (hn₀ : n₀ ≠ 0)
    (hle : linearFactorQuadrics n₀ ≤ D.M) :
    Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8 := by
  have hlfq : Module.finrank ℝ (linearFactorQuadrics n₀) = 3 :=
    finrank_linearFactorQuadrics hn₀
  have hM := D.finrank_M
  obtain ⟨m₄, hm₄M, hm₄⟩ : ∃ m₄ ∈ D.M, m₄ ∉ linearFactorQuadrics n₀ := by
    by_contra hcon
    push Not at hcon
    have hle' : D.M ≤ linearFactorQuadrics n₀ := fun x hx ↦ hcon x hx
    have := Submodule.finrank_mono hle'
    omega
  have hm₄ne : m₄ ≠ 0 := by
    rintro rfl
    exact hm₄ (Submodule.zero_mem _)
  have hMeq : linearFactorQuadrics n₀ ⊔ (ℝ ∙ m₄) = D.M := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hm₄M)
    · have hinf : linearFactorQuadrics n₀ ⊓ (ℝ ∙ m₄) = ⊥ := by
        rw [← disjoint_iff]
        exact (Submodule.disjoint_span_singleton' hm₄ne).mpr hm₄
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (linearFactorQuadrics n₀) (ℝ ∙ m₄)
      rw [hinf, finrank_bot, hlfq, finrank_span_singleton hm₄ne] at h
      omega
  let A : Submodule ℝ (Form 3) := LinearMap.range (formMulLeft (b := 2) n₀)
  let B : Submodule ℝ (Form 3) := LinearMap.range (formMulLeft (b := 1) m₄)
  have hA : Module.finrank ℝ A = 6 := by
    show Module.finrank ℝ (LinearMap.range (formMulLeft (b := 2) n₀)) = 6
    rw [LinearMap.finrank_range_of_inj (formMulLeft_injective hn₀),
      finrank_form_two]
  have hB : Module.finrank ℝ B = 3 := by
    show Module.finrank ℝ (LinearMap.range (formMulLeft (b := 1) m₄)) = 3
    rw [LinearMap.finrank_range_of_inj (formMulLeft_injective hm₄ne),
      finrank_form_one]
  have hinf : 1 ≤ Module.finrank ℝ (A ⊓ B : Submodule ℝ (Form 3)) := by
    have hmem : formMul n₀ m₄ ∈ A ⊓ B := by
      refine ⟨⟨m₄, rfl⟩, ⟨n₀, ?_⟩⟩
      apply Subtype.ext
      exact formMul_comm m₄ n₀
    have hne : formMul n₀ m₄ ≠ 0 := by
      intro hzero
      have hval := congrArg Subtype.val hzero
      rw [formMul_val, Submodule.coe_zero, mul_eq_zero] at hval
      rcases hval with h | h
      · exact hn₀ (Subtype.ext h)
      · exact hm₄ne (Subtype.ext h)
    have hbot : (A ⊓ B : Submodule ℝ (Form 3)) ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hmem
      exact hne hmem
    have hpos : 0 < Module.finrank ℝ (A ⊓ B : Submodule ℝ (Form 3)) := by
      rw [Nat.pos_iff_ne_zero]
      intro hzero
      exact hbot (Submodule.finrank_eq_zero.mp hzero)
    exact hpos
  have hsup : Module.finrank ℝ (A ⊔ B : Submodule ℝ (Form 3)) ≤ 8 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    omega
  have hprod : submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) ≤ A ⊔ B := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨m, hm⟩, ℓ⟩ := x
    rw [← hMeq] at hm
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hm
    obtain ⟨ℓ', hℓ'⟩ := hp
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hq
    show formMul m (ℓ : Form 1) ∈ A ⊔ B
    have hEq : formMul m (ℓ : Form 1) =
        formMul n₀ (formMul ℓ' (ℓ : Form 1)) + t • formMul m₄ (ℓ : Form 1) := by
      apply Subtype.ext
      rw [← hpq, ← ht, ← hℓ']
      change ((formMul n₀ ℓ' + t • m₄ : Form 2) : Poly) * (ℓ : Form 1) =
        ((formMul n₀ (formMul ℓ' (ℓ : Form 1)) +
          t • formMul m₄ (ℓ : Form 1) : Form 3) : Poly)
      simp only [Submodule.coe_add, formMul_val, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨_, rfl⟩))
  exact (Submodule.finrank_mono hprod).trans hsup

end RealProductBound

section ComplexifiedM

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- The real part of a polynomial over `K` is homogeneous when the
polynomial is. -/
theorem rePoly_isHomogeneous (hK : Module.finrank ℝ K = 2)
    {p : HomPolyK K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (rePoly hK p).IsHomogeneous d := by
  intro m hm
  apply hp
  intro hzero
  apply hm
  rw [coeff_rePoly, hzero, map_zero]

theorem imPoly_isHomogeneous (hK : Module.finrank ℝ K = 2)
    {p : HomPolyK K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (imPoly hK p).IsHomogeneous d := by
  intro m hm
  apply hp
  intro hzero
  apply hm
  rw [coeff_imPoly, hzero, map_zero]

theorem rePoly_smul_complexifyHom (hK : Module.finrank ℝ K = 2) (c : K)
    (q : HomPoly) :
    rePoly hK (c • complexifyHom K q) = realPart hK c • q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_rePoly, MvPolynomial.coeff_smul, coeff_complexifyHom,
    MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A homogeneous polynomial over `K` fixed by conjugation is the
complexification of a real tagged form. -/
theorem exists_complexifyForm_eq_of_conjPoly_eq_self
    (hK : Module.finrank ℝ K = 2) {p : HomPolyK K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hconj : conjPoly hK p = p) :
    ∃ f : Form d, complexifyForm K f = p := by
  obtain ⟨p₀, rfl⟩ := (conjPoly_eq_self_iff hK).mp hconj
  have hp₀ : p₀.IsHomogeneous d :=
    MvPolynomial.IsHomogeneous.of_map (f := algebraMap ℝ K)
      (algebraMap ℝ K).injective hp
  obtain ⟨f, hf⟩ := exists_form_homogenizeForm_eq_of_isHomogeneous hp₀
  exact ⟨f, by rw [complexifyForm_apply, hf]⟩

namespace CommonFactor44SyzygyData

variable (D : CommonFactor44SyzygyData)

/-- `Mκ` is stable under conjugation. -/
theorem conjPoly_mem_Mκ (hK : Module.finrank ℝ K = 2) {p : HomPolyK K}
    (hp : p ∈ D.Mκ K) : conjPoly hK p ∈ D.Mκ K := by
  refine Submodule.span_induction (p := fun x _ ↦ conjPoly hK x ∈ D.Mκ K)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨m, hm, rfl⟩
    rw [complexifyForm_apply, conjPoly_complexifyHom]
    exact D.complexifyForm_mem_Mκ K hm
  · show conjPoly hK 0 ∈ D.Mκ K
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    show conjPoly hK (x + y) ∈ D.Mκ K
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    show conjPoly hK (c • x) ∈ D.Mκ K
    rw [conjPoly_smul]
    exact Submodule.smul_mem _ _ hx

/-- A real quadric whose complexification lies in `Mκ` lies in `M`. -/
theorem mem_M_of_complexifyForm_mem_Mκ (hK : Module.finrank ℝ K = 2)
    {m : Form 2} (hm : complexifyForm K m ∈ D.Mκ K) : m ∈ D.M := by
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 4) ℝ D.M) := by
    letI : Module.Free ℝ D.M := Module.Free.of_divisionRing ℝ D.M
    exact ⟨Module.finBasisOfFinrankEq ℝ D.M D.finrank_M⟩
  have hle : D.Mκ K ≤ Submodule.span K
      (Set.range fun i ↦ complexifyForm K (b i : Form 2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : Form 2) := by
      have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at h
      exact h.symm
    rw [hx', map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hle hm)
  have hre := congrArg (rePoly hK) hc
  rw [map_sum, complexifyForm_apply, rePoly_complexifyHom] at hre
  simp only [complexifyForm_apply, rePoly_smul_complexifyHom] at hre
  have hm' : m = ∑ i, realPart hK (c i) • (b i : Form 2) := by
    apply homogenizeForm_injective 2
    change homogenizeFormLinear 2 m = homogenizeFormLinear 2 _
    rw [map_sum (homogenizeFormLinear 2)]
    simp only [homogenizeFormLinear_apply] at hre ⊢
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [homogenizeForm_smul, MvPolynomial.smul_eq_C_mul]
  rw [hm']
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).2

end CommonFactor44SyzygyData

end ComplexifiedM

section Chart

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- The conjugate evaluation point. -/
def conjEvalPoint (hK : Module.finrank ℝ K = 2) (rho₁ : Form 1 →ₗ[ℝ] K) :
    Fin 3 → K :=
  fun i ↦ realConj hK (evalPoint rho₁ i)

@[simp] theorem conjPoly_complexifyForm (hK : Module.finrank ℝ K = 2) {d : ℕ}
    (f : Form d) : conjPoly hK (complexifyForm K f) = complexifyForm K f := by
  rw [complexifyForm_apply, conjPoly_complexifyHom]

@[simp] theorem conjPoly_C (hK : Module.finrank ℝ K = 2) (c : K) :
    conjPoly hK (MvPolynomial.C c) = MvPolynomial.C (realConj hK c) := by
  rw [conjPoly_apply, MvPolynomial.map_C]
  rfl

theorem eval_conjEvalPoint (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (p : HomPolyK K) :
    MvPolynomial.eval (conjEvalPoint hK rho₁) (conjPoly hK p) =
      realConj hK (MvPolynomial.eval (evalPoint rho₁) p) :=
  eval_conjPoly hK (evalPoint rho₁) p

/-- Real forms evaluate at the conjugate point through `realConj ∘ rho₁`. -/
theorem eval_conjEvalPoint_complexifyForm (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) {d : ℕ} (f : Form d) :
    MvPolynomial.eval (conjEvalPoint hK rho₁) (complexifyForm K f) =
      realConj hK (MvPolynomial.eval (evalPoint rho₁) (complexifyForm K f)) := by
  rw [← eval_conjEvalPoint hK rho₁, complexifyForm_apply, conjPoly_complexifyHom]

theorem eval_conjEvalPoint_complexifyForm_one (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (f : Form 1) :
    MvPolynomial.eval (conjEvalPoint hK rho₁) (complexifyForm K f) =
      realConj hK (rho₁ f) := by
  rw [eval_conjEvalPoint_complexifyForm, eval_complexifyForm_one]

variable (hK : Module.finrank ℝ K = 2) (rho₁ : Form 1 →ₗ[ℝ] K)
  {g e e₁ : Form 1} (hgKer : LinearMap.ker rho₁ = ℝ ∙ g)
  (he : rho₁ e = 1) (he₁ : rho₁ e₁ = nonrealUnit hK)

omit [FiniteDimensional ℝ K] in
include hgKer in
theorem rho₁_g_eq_zero : rho₁ g = 0 := by
  have hmem : g ∈ LinearMap.ker rho₁ := by
    rw [hgKer]
    exact Submodule.mem_span_singleton_self g
  exact hmem

include hgKer he he₁ in
/-- Every real linear form is a combination of `g`, `e`, `e₁`. -/
theorem exists_real_coords_linear (f : Form 1) :
    ∃ α β γ : ℝ, f = α • g + β • e + γ • e₁ := by
  have hmem : f - realPart hK (rho₁ f) • e - imagPart hK (rho₁ f) • e₁ ∈
      LinearMap.ker rho₁ := by
    rw [LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, he, he₁]
    have h := realPart_add_imagPart_smul hK (rho₁ f)
    rw [Algebra.algebraMap_eq_smul_one] at h
    nth_rw 1 [h]
    abel
  rw [hgKer] at hmem
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨α, realPart hK (rho₁ f), imagPart hK (rho₁ f), ?_⟩
  rw [hα]
  abel

include hgKer he he₁ in
/-- Every homogeneous linear form over `K` is a `K`-combination of the
complexified `g`, `e`, `e₁`. -/
theorem exists_coords_of_isHomogeneous_one {ℓ : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) :
    ∃ κ₀ κ₁ κ₂ : K, ℓ = κ₀ • complexifyForm K g + κ₁ • complexifyForm K e +
      κ₂ • complexifyForm K e₁ := by
  obtain ⟨a, ha⟩ := exists_form_homogenizeForm_eq_of_isHomogeneous
    (rePoly_isHomogeneous hK hℓ)
  obtain ⟨b, hb⟩ := exists_form_homogenizeForm_eq_of_isHomogeneous
    (imPoly_isHomogeneous hK hℓ)
  obtain ⟨α, β, γ, hαβγ⟩ := exists_real_coords_linear hK rho₁ hgKer he he₁ a
  obtain ⟨α', β', γ', hαβγ'⟩ := exists_real_coords_linear hK rho₁ hgKer he he₁ b
  have hsplit := rePoly_add_nonrealUnit_smul_imPoly hK ℓ
  rw [← ha, ← hb, ← complexifyForm_apply, ← complexifyForm_apply, hαβγ, hαβγ',
    map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_smul, map_smul] at hsplit
  refine ⟨algebraMap ℝ K α + nonrealUnit hK * algebraMap ℝ K α',
    algebraMap ℝ K β + nonrealUnit hK * algebraMap ℝ K β',
    algebraMap ℝ K γ + nonrealUnit hK * algebraMap ℝ K γ', ?_⟩
  rw [hsplit]
  simp only [add_smul, mul_smul, smul_add, algebraMap_smul]
  abel

include hgKer he he₁ in
/-- The complexified `g`, `e`, `e₁` are `K`-linearly independent. -/
theorem eq_zero_of_combination_eq_zero (hg : g ≠ 0) {a b c : K}
    (h : a • complexifyForm K g + b • complexifyForm K e +
      c • complexifyForm K e₁ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hreal : LinearIndependent ℝ ![g, e, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ht
    have hρ := congrArg rho₁ ht
    rw [map_add, map_add, map_smul, map_smul, map_smul, rho₁_g_eq_zero rho₁ hgKer,
      he, he₁, smul_zero, zero_add, map_zero] at hρ
    have hcoords : algebraMap ℝ K (t 1) + t 2 • nonrealUnit hK =
        algebraMap ℝ K 0 + (0 : ℝ) • nonrealUnit hK := by
      rw [map_zero, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      exact hρ
    obtain ⟨h1, h2⟩ := real_coords_unique (nonrealUnit_not_mem_range hK) hcoords
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at ht
    have h0 : t 0 = 0 := by
      rcases smul_eq_zero.mp ht with h | h
      · exact h
      · exact absurd h hg
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hKLI := LinearIndependent.complexify hK (f := fun i ↦ homogenizeForm (![g, e, e₁] i))
    (hreal.map' (homogenizeFormLinear 1)
      (LinearMap.ker_eq_bot.mpr (homogenizeForm_injective 1)))
  rw [Fintype.linearIndependent_iff] at hKLI
  have := hKLI ![a, b, c] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact h)
  exact ⟨this 0, this 1, this 2⟩

include hgKer he he₁ in
/-- Linear forms vanishing at the evaluation point are combinations of
`g` and `e₁ - θ e`. -/
theorem exists_coords_of_eval_eq_zero {ℓ : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hev : MvPolynomial.eval (evalPoint rho₁) ℓ = 0) :
    ∃ κ₀ κ₂ : K, ℓ = κ₀ • complexifyForm K g +
      κ₂ • (complexifyForm K e₁ - nonrealUnit hK • complexifyForm K e) := by
  obtain ⟨κ₀, κ₁, κ₂, hℓ'⟩ :=
    exists_coords_of_isHomogeneous_one hK rho₁ hgKer he he₁ hℓ
  rw [hℓ', map_add, map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
    MvPolynomial.smul_eval, eval_complexifyForm_one,
    eval_complexifyForm_one, eval_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer,
    he, he₁, mul_zero, zero_add, mul_one] at hev
  refine ⟨κ₀, κ₂, ?_⟩
  rw [hℓ', show κ₁ = -(κ₂ * nonrealUnit hK) by linear_combination hev]
  simp only [smul_sub, smul_smul, neg_smul]
  abel

include hgKer he he₁ in
/-- Linear forms vanishing at the conjugate evaluation point are
combinations of `g` and `e₁ + θ e`. -/
theorem exists_coords_of_eval_conj_eq_zero {ℓ : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1)
    (hev : MvPolynomial.eval (conjEvalPoint hK rho₁) ℓ = 0) :
    ∃ κ₀ κ₂ : K, ℓ = κ₀ • complexifyForm K g +
      κ₂ • (complexifyForm K e₁ + nonrealUnit hK • complexifyForm K e) := by
  obtain ⟨κ₀, κ₁, κ₂, hℓ'⟩ :=
    exists_coords_of_isHomogeneous_one hK rho₁ hgKer he he₁ hℓ
  rw [hℓ', map_add, map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
    MvPolynomial.smul_eval,
    eval_conjEvalPoint_complexifyForm_one, eval_conjEvalPoint_complexifyForm_one,
    eval_conjEvalPoint_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer,
    he, he₁, map_zero, map_one, realConj_nonrealUnit, mul_zero, zero_add,
    mul_one] at hev
  refine ⟨κ₀, κ₂, ?_⟩
  rw [hℓ', show κ₁ = κ₂ * nonrealUnit hK by linear_combination hev]
  simp only [smul_add, smul_smul]
  abel

include hgKer he he₁ in
/-- A linear form vanishing at both the evaluation point and its
conjugate is a multiple of `g`. -/
theorem exists_smul_g_of_eval_eq_zero_of_eval_conj_eq_zero {ℓ : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1)
    (hev : MvPolynomial.eval (evalPoint rho₁) ℓ = 0)
    (hev' : MvPolynomial.eval (conjEvalPoint hK rho₁) ℓ = 0) :
    ∃ κ₀ : K, ℓ = κ₀ • complexifyForm K g := by
  obtain ⟨κ₀, κ₁, κ₂, hℓ'⟩ :=
    exists_coords_of_isHomogeneous_one hK rho₁ hgKer he he₁ hℓ
  rw [hℓ', map_add, map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
    MvPolynomial.smul_eval, eval_complexifyForm_one,
    eval_complexifyForm_one, eval_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer,
    he, he₁, mul_zero, zero_add, mul_one] at hev
  rw [hℓ', map_add, map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
    MvPolynomial.smul_eval,
    eval_conjEvalPoint_complexifyForm_one, eval_conjEvalPoint_complexifyForm_one,
    eval_conjEvalPoint_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer,
    he, he₁, map_zero, map_one, realConj_nonrealUnit, mul_zero, zero_add,
    mul_one] at hev'
  have hκ₂ : κ₂ = 0 := by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
    have h2 : κ₂ * nonrealUnit hK = 0 := by linear_combination (hev - hev') / 2
    exact (mul_eq_zero.mp h2).resolve_right (nonrealUnit_ne_zero hK)
  have hκ₁ : κ₁ = 0 := by
    rw [hκ₂] at hev
    linear_combination hev
  refine ⟨κ₀, ?_⟩
  rw [hℓ', hκ₁, hκ₂, zero_smul, zero_smul, add_zero, add_zero]

end Chart

section Helpers

variable {K : Type*} [Field K]

theorem isHomogeneous_smul_of_isHomogeneous {p : HomPolyK K} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) : (c • p).IsHomogeneous d := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact hp.C_mul c

theorem eq_neg_inv_smul_of_add_smul_eq_zero {V : Type*} [AddCommGroup V]
    [Module K V] {t : K} (ht : t ≠ 0) {x y : V} (h : y + t • x = 0) :
    x = (-t⁻¹) • y := by
  calc x = (t⁻¹ * t) • x := by rw [inv_mul_cancel₀ ht, one_smul]
    _ = t⁻¹ • (t • x) := by rw [mul_smul]
    _ = t⁻¹ • (-y) := by rw [eq_neg_of_add_eq_zero_right h]
    _ = (-t⁻¹) • y := by rw [smul_neg, neg_smul]

/-- A linearly independent family inside a submodule of the same
dimension spans it. -/
theorem span_range_eq_of_linearIndependent_of_finrank
    {V : Type*} [AddCommGroup V] [Module K V] {k : ℕ} {v : Fin k → V}
    (hv : LinearIndependent K v) {W : Submodule K V} (hmem : ∀ i, v i ∈ W)
    (hW : Module.finrank K W = k) (hk : 0 < k) :
    Submodule.span K (Set.range v) = W := by
  haveI : FiniteDimensional K W := Module.finite_of_finrank_pos (hW ▸ hk)
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  · rw [finrank_span_eq_card hv, Fintype.card_fin, hW]

/-- A linear form divisible by a nonzero linear form is a scalar
multiple of it. -/
theorem exists_smul_of_linear_dvd_linear {ℓ ℓ' : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0) (hℓ' : ℓ'.IsHomogeneous 1)
    (h : ℓ ∣ ℓ') : ∃ c : K, ℓ' = c • ℓ := by
  obtain ⟨c, hc⟩ := exists_C_mul_of_linear_dvd_linear hℓ hne hℓ' h
  exact ⟨c, by rw [hc, MvPolynomial.smul_eq_C_mul]⟩

end Helpers

section NonrealFacts

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
variable (hK : Module.finrank ℝ K = 2) {n : HomPolyK K}
  (hn₁ : n.IsHomogeneous 1) (hn : n ≠ 0)
  (hnonreal : ¬ ∃ (n₀ : Form 1) (κ : K), n = κ • complexifyForm K n₀)

theorem eval_evalPoint_conjPoly (rho₁ : Form 1 →ₗ[ℝ] K) (p : HomPolyK K) :
    MvPolynomial.eval (evalPoint rho₁) (conjPoly hK p) =
      realConj hK (MvPolynomial.eval (conjEvalPoint hK rho₁) p) := by
  have h := eval_conjPoly hK (conjEvalPoint hK rho₁) p
  have hpt : (fun i ↦ realConj hK (conjEvalPoint hK rho₁ i)) = evalPoint rho₁ := by
    funext i
    simp [conjEvalPoint]
  rw [hpt] at h
  exact h

include hn₁ hn hnonreal in
/-- A nonreal linear form is not proportional to its conjugate. -/
theorem conjPoly_ne_smul_of_nonreal (κ : K) : conjPoly hK n ≠ κ • n := by
  intro hκ
  apply hnonreal
  by_cases h1 : 1 + κ = 0
  · have hκ' : κ = -1 := by linear_combination h1
    have hreal : conjPoly hK (nonrealUnit hK • n) = nonrealUnit hK • n := by
      rw [conjPoly_smul, realConj_nonrealUnit, hκ, hκ', smul_smul, neg_mul,
        mul_neg, mul_one, neg_neg]
    obtain ⟨m₀, hm₀⟩ := exists_complexifyForm_eq_of_conjPoly_eq_self hK
      (isHomogeneous_smul_of_isHomogeneous hn₁ _) hreal
    refine ⟨m₀, (nonrealUnit hK)⁻¹, ?_⟩
    rw [hm₀, smul_smul, inv_mul_cancel₀ (nonrealUnit_ne_zero hK), one_smul]
  · have hreal : conjPoly hK ((1 + κ) • n) = (1 + κ) • n := by
      rw [conjPoly_smul, hκ, smul_smul]
      have hnn : n = realConj hK κ • conjPoly hK n := by
        conv_lhs => rw [← conjPoly_conjPoly hK n, hκ, conjPoly_smul]
      rw [hκ] at hnn
      rw [smul_smul] at hnn
      have hκκ : realConj hK κ * κ = 1 := by
        by_contra hne
        have h0 : (realConj hK κ * κ - 1) • n = 0 := by
          rw [sub_smul, one_smul, ← hnn, sub_self]
        rcases smul_eq_zero.mp h0 with h | h
        · exact hne (sub_eq_zero.mp h)
        · exact hn h
      rw [map_add, map_one, add_mul, one_mul, hκκ, add_comm]
    obtain ⟨m₀, hm₀⟩ := exists_complexifyForm_eq_of_conjPoly_eq_self hK
      (isHomogeneous_smul_of_isHomogeneous hn₁ _) hreal
    refine ⟨m₀, (1 + κ)⁻¹, ?_⟩
    rw [hm₀, smul_smul, inv_mul_cancel₀ h1, one_smul]

include hn₁ hn hnonreal in
theorem eq_zero_of_smul_add_smul_conjPoly {a b : K}
    (h : a • n + b • conjPoly hK n = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply conjPoly_ne_smul_of_nonreal hK hn₁ hn hnonreal (-(b⁻¹ * a))
    rw [neg_smul, mul_smul, eq_neg_iff_add_eq_zero]
    rw [show a • n + b • conjPoly hK n = b • (b⁻¹ • (a • n) + conjPoly hK n) by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hb, one_smul]] at h
    rcases smul_eq_zero.mp h with h | h
    · exact absurd h hb
    · rw [← h]
      abel
  rw [hb, zero_smul, add_zero] at h
  refine ⟨?_, hb⟩
  rcases smul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hn

include hn₁ hn hnonreal in
theorem not_dvd_conjPoly_of_nonreal : ¬ n ∣ conjPoly hK n := by
  intro hdvd
  obtain ⟨c, hc⟩ := exists_smul_of_linear_dvd_linear hn₁ hn
    (conjPoly_isHomogeneous hK hn₁) hdvd
  exact conjPoly_ne_smul_of_nonreal hK hn₁ hn hnonreal c hc

omit [FiniteDimensional ℝ K] in
include hn₁ hnonreal in
theorem not_complexifyForm_dvd_of_nonreal {g : Form 1} (hg : g ≠ 0) :
    ¬ complexifyForm K g ∣ n := by
  intro hdvd
  have hgne : complexifyForm K g ≠ 0 := by
    rwa [Ne, complexifyForm_eq_zero_iff]
  obtain ⟨c, hc⟩ := exists_smul_of_linear_dvd_linear
    (complexifyForm_isHomogeneous K g) hgne hn₁ hdvd
  exact hnonreal ⟨g, c, hc⟩

include hn₁ hnonreal in
theorem not_complexifyForm_dvd_conjPoly_of_nonreal {g : Form 1} (hg : g ≠ 0) :
    ¬ complexifyForm K g ∣ conjPoly hK n := by
  intro hdvd
  have hgne : complexifyForm K g ≠ 0 := by
    rwa [Ne, complexifyForm_eq_zero_iff]
  obtain ⟨c, hc⟩ := exists_smul_of_linear_dvd_linear
    (complexifyForm_isHomogeneous K g) hgne (conjPoly_isHomogeneous hK hn₁) hdvd
  apply hnonreal
  refine ⟨g, realConj hK c, ?_⟩
  rw [← conjPoly_conjPoly hK n, hc, conjPoly_smul, complexifyForm_apply,
    conjPoly_complexifyHom]

end NonrealFacts

section RealCase

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- Case (i): a nonzero real linear form `n₀` with `n₀ · L ⊆ Mκ` gives
`n₀ · S₁ ⊆ M`, hence `dim (M · S₁) ≤ 8`. -/
theorem CommonFactor44SyzygyData.finrank_product_le_eight_of_real_obstruction
    (D : CommonFactor44SyzygyData) (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    {n₀ : Form 1} (hn₀ : n₀ ≠ 0)
    (hnL : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
      complexifyForm K n₀ * ℓ ∈ D.Mκ K) :
    Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8 := by
  obtain ⟨e, he⟩ := hrho₁ 1
  obtain ⟨e₁, he₁⟩ := hrho₁ (nonrealUnit hK)
  have key : ∀ f : Form 1, complexifyForm K n₀ * complexifyForm K f -
      rho₁ f • (complexifyForm K n₀ * complexifyForm K e) ∈ D.Mκ K := by
    intro f
    have h := hnL (complexifyForm K f - rho₁ f • complexifyForm K e)
      ((complexifyForm_isHomogeneous K f).sub
        (isHomogeneous_smul_of_isHomogeneous (complexifyForm_isHomogeneous K e) _))
      (by
        rw [map_sub, MvPolynomial.smul_eval, eval_complexifyForm_one,
          eval_complexifyForm_one, he, mul_one, sub_self])
    rwa [mul_sub, mul_smul_comm] at h
  have he' : complexifyForm K n₀ * complexifyForm K e ∈ D.Mκ K := by
    have h₁ := key e₁
    rw [he₁] at h₁
    have h₂ := D.conjPoly_mem_Mκ hK h₁
    simp only [map_sub, conjPoly_smul, realConj_nonrealUnit, map_mul,
      conjPoly_complexifyForm, neg_smul, sub_neg_eq_add] at h₂
    have h₃ := Submodule.sub_mem _ h₂ h₁
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
    have h2θ : (2 * nonrealUnit hK) ≠ 0 :=
      mul_ne_zero two_ne_zero (nonrealUnit_ne_zero hK)
    have h₄ := Submodule.smul_mem _ (2 * nonrealUnit hK)⁻¹ h₃
    rw [show complexifyForm K n₀ * complexifyForm K e₁ +
        nonrealUnit hK • (complexifyForm K n₀ * complexifyForm K e) -
        (complexifyForm K n₀ * complexifyForm K e₁ -
          nonrealUnit hK • (complexifyForm K n₀ * complexifyForm K e)) =
        (2 * nonrealUnit hK) • (complexifyForm K n₀ * complexifyForm K e) by
        rw [two_mul, add_smul]
        abel, smul_smul, inv_mul_cancel₀ h2θ, one_smul] at h₄
    exact h₄
  have hall : ∀ f : Form 1, complexifyForm K n₀ * complexifyForm K f ∈ D.Mκ K := by
    intro f
    have h := Submodule.add_mem _ (key f) (Submodule.smul_mem _ (rho₁ f) he')
    rwa [sub_add_cancel] at h
  apply D.finrank_product_le_eight_of_linearFactor_le hn₀
  rintro _ ⟨f, rfl⟩
  show formMul n₀ f ∈ D.M
  apply D.mem_M_of_complexifyForm_mem_Mκ hK
  have h := hall f
  rw [← complexifyForm_formMul] at h
  exact h

end RealCase

section CaseTwo

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

open MvPolynomial in
/-- Case (ii): a nonreal `n` with `n · L ⊆ Mκ` not vanishing at the
conjugate point forces `g ∣ c'`, a contradiction. -/
theorem CommonFactor44SyzygyData.false_of_nonreal_obstruction_of_eval_conj_ne_zero
    (D : CommonFactor44SyzygyData) (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    {n : HomPolyK K} (hn₁ : n.IsHomogeneous 1) (hn : n ≠ 0)
    (hnonreal : ¬ ∃ (n₀ : Form 1) (κ : K), n = κ • complexifyForm K n₀)
    (hnL : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 → n * ℓ ∈ D.Mκ K)
    (hn' : MvPolynomial.eval (conjEvalPoint hK rho₁) n ≠ 0)
    (c' : Form 3) (hc'g : ∀ q : Form 2, c' ≠ formMul D.g q)
    (hc' : ∀ W : Submodule K (HomPolyK K),
      (∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
        MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
        ∀ m ∈ D.Mκ K, ℓ * m ∈ W) → complexifyForm K c' ∈ W) : False := by
  obtain ⟨e, he⟩ := hrho₁ 1
  obtain ⟨e₁, he₁⟩ := hrho₁ (nonrealUnit hK)
  have hg : D.g ≠ 0 := D.g_ne_zero
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hindep : ∀ a b c : K, a • complexifyForm K D.g + b • complexifyForm K e +
      c • complexifyForm K e₁ = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
    fun a b c hab ↦ eq_zero_of_combination_eq_zero hK rho₁ hgKer he he₁ hg hab
  have hcoords : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
      ∃ κ₀ κ₂ : K, ℓ = κ₀ • complexifyForm K D.g +
        κ₂ • (complexifyForm K e₁ - nonrealUnit hK • complexifyForm K e) :=
    fun ℓ hℓ hev ↦ exists_coords_of_eval_eq_zero hK rho₁ hgKer he he₁ hℓ hev
  have hevĝ : MvPolynomial.eval (evalPoint rho₁) (complexifyForm K D.g) = 0 := by
    rw [eval_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer]
  have hevê : MvPolynomial.eval (evalPoint rho₁) (complexifyForm K e) = 1 := by
    rw [eval_complexifyForm_one, he]
  have hevê₁ : MvPolynomial.eval (evalPoint rho₁) (complexifyForm K e₁) =
      nonrealUnit hK := by
    rw [eval_complexifyForm_one, he₁]
  have hθne : nonrealUnit hK ≠ 0 := nonrealUnit_ne_zero hK
  have hθconj : realConj hK (nonrealUnit hK) = -nonrealUnit hK :=
    realConj_nonrealUnit hK
  have hevn'pre : MvPolynomial.eval (evalPoint rho₁) (conjPoly hK n) ≠ 0 := by
    rw [eval_evalPoint_conjPoly]
    intro hzero
    apply hn'
    apply realConj_injective hK
    rw [hzero, map_zero]
  have hconjĝ : conjPoly hK (complexifyForm K D.g) = complexifyForm K D.g :=
    conjPoly_complexifyForm hK D.g
  have hconjê : conjPoly hK (complexifyForm K e) = complexifyForm K e :=
    conjPoly_complexifyForm hK e
  have hconjê₁ : conjPoly hK (complexifyForm K e₁) = complexifyForm K e₁ :=
    conjPoly_complexifyForm hK e₁
  have hĝ₁ : (complexifyForm K D.g).IsHomogeneous 1 := complexifyForm_isHomogeneous K D.g
  have hê₁' : (complexifyForm K e).IsHomogeneous 1 := complexifyForm_isHomogeneous K e
  have hê₁₁ : (complexifyForm K e₁).IsHomogeneous 1 := complexifyForm_isHomogeneous K e₁
  have hĝne : complexifyForm K D.g ≠ 0 := by rwa [Ne, complexifyForm_eq_zero_iff]
  have hnn' : ¬ n ∣ conjPoly hK n := not_dvd_conjPoly_of_nonreal hK hn₁ hn hnonreal
  have hn'₁ : (conjPoly hK n).IsHomogeneous 1 := conjPoly_isHomogeneous hK hn₁
  have hn'ne : conjPoly hK n ≠ 0 := by
    intro hzero
    apply hn
    rw [← conjPoly_conjPoly hK n, hzero, map_zero]
  have hconjn' : conjPoly hK (conjPoly hK n) = n := conjPoly_conjPoly hK n
  have hdescent : ∀ q : HomPolyK K, complexifyForm K c' = complexifyForm K D.g * q →
      False := by
    intro q hq
    obtain ⟨q₀, hq₀⟩ := exists_formMul_of_complexifyForm_dvd hK ⟨q, hq⟩
    exact hc'g q₀ hq₀
  set θ := nonrealUnit hK with hθ
  set ĝ := complexifyForm K D.g with hĝ
  set ê := complexifyForm K e with hê
  set ê₁ := complexifyForm K e₁ with hê₁
  set n' := conjPoly hK n with hn'def
  set pt := evalPoint rho₁ with hpt
  clear_value θ ĝ ê ê₁ n' pt
  obtain ⟨h, hh⟩ : ∃ h : HomPolyK K, h = ê₁ - θ • ê := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : HomPolyK K, h' = ê₁ + θ • ê := ⟨_, rfl⟩
  have hĝprime : Prime ĝ := prime_of_isHomogeneous_one hĝ₁ hĝne
  have hnprime : Prime n := prime_of_isHomogeneous_one hn₁ hn
  have hh₁ : h.IsHomogeneous 1 := by
    rw [hh]
    exact hê₁₁.sub (isHomogeneous_smul_of_isHomogeneous hê₁' _)
  have hh'₁ : h'.IsHomogeneous 1 := by
    rw [hh']
    exact hê₁₁.add (isHomogeneous_smul_of_isHomogeneous hê₁' _)
  have hconjh : conjPoly hK h = h' := by
    rw [hh, hh', map_sub, conjPoly_smul, hconjê, hconjê₁, hθconj, neg_smul,
      sub_neg_eq_add]
  have hconjh' : conjPoly hK h' = h := by
    rw [← hconjh, conjPoly_conjPoly]
  have hevh : eval pt h = 0 := by
    rw [hh, map_sub, smul_eval, hevê, hevê₁, mul_one, sub_self]
  have hindep3 : ∀ a b c : K, a • ĝ + b • h + c • h' = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c habc
    have h0 : a • ĝ + (c * θ - b * θ) • ê + (b + c) • ê₁ = 0 := by
      rw [← habc, hh, hh']
      simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul]
      abel
    obtain ⟨ha, hb, hc⟩ := hindep _ _ _ h0
    have hbc : c - b = 0 := by
      have : (c - b) * θ = 0 := by linear_combination hb
      exact (mul_eq_zero.mp this).resolve_right hθne
    refine ⟨ha, ?_, ?_⟩
    · linear_combination (hc - hbc) / 2
    · linear_combination (hc + hbc) / 2
  have hgh : ¬ ĝ ∣ h := by
    intro hdvd
    obtain ⟨μ, hμ⟩ := exists_smul_of_linear_dvd_linear hĝ₁ hĝne hh₁ hdvd
    have := (hindep3 μ (-1) 0 (by rw [hμ, neg_smul, one_smul, zero_smul, add_zero,
      add_neg_cancel])).2.1
    exact one_ne_zero (neg_eq_zero.mp this)
  -- the four generators of `Mκ`
  have m1 : n * ĝ ∈ D.Mκ K := hnL ĝ hĝ₁ hevĝ
  have m2 : n * h ∈ D.Mκ K := hnL h hh₁ hevh
  have m3 : n' * ĝ ∈ D.Mκ K := by
    have := D.conjPoly_mem_Mκ hK m1
    rwa [map_mul, hconjĝ, ← hn'def] at this
  have m4 : n' * h' ∈ D.Mκ K := by
    have := D.conjPoly_mem_Mκ hK m2
    rwa [map_mul, hconjh, ← hn'def] at this
  let v4 : Fin 4 → HomPolyK K := ![n * ĝ, n * h, n' * ĝ, n' * h']
  have hv4 : LinearIndependent K v4 := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [Fin.sum_univ_four, Matrix.cons_val, v4] at ht
    have hsplit : n * (t 0 • ĝ + t 1 • h) + n' * (t 2 • ĝ + t 3 • h') = 0 := by
      simp only [smul_eq_C_mul] at ht ⊢
      linear_combination ht
    have hdvd : n ∣ n' * (t 2 • ĝ + t 3 • h') :=
      ⟨-(t 0 • ĝ + t 1 • h), by linear_combination hsplit⟩
    have hdvd' : n ∣ t 2 • ĝ + t 3 • h' :=
      (hnprime.dvd_or_dvd hdvd).resolve_left hnn'
    obtain ⟨μ, hμ⟩ := exists_smul_of_linear_dvd_linear hn₁ hn
      ((isHomogeneous_smul_of_isHomogeneous hĝ₁ _).add
        (isHomogeneous_smul_of_isHomogeneous hh'₁ _)) hdvd'
    have hcancel : t 0 • ĝ + t 1 • h = -(μ • n') := by
      apply mul_left_cancel₀ hn
      rw [hμ] at hsplit
      simp only [smul_eq_C_mul] at hsplit ⊢
      linear_combination hsplit
    have hμ0 : μ = 0 := by
      have := congrArg (eval pt) hcancel
      rw [map_add, smul_eval, smul_eval, hevĝ, hevh, map_neg, smul_eval,
        mul_zero, mul_zero, add_zero, zero_eq_neg] at this
      exact (mul_eq_zero.mp this).resolve_right hevn'pre
    rw [hμ0, zero_smul, neg_zero] at hcancel
    rw [hμ0, zero_smul] at hμ
    obtain ⟨h0, h1, -⟩ := hindep3 (t 0) (t 1) 0 (by rw [zero_smul, add_zero, hcancel])
    obtain ⟨h2, -, h3⟩ := hindep3 (t 2) 0 (t 3) (by rw [zero_smul, add_zero, hμ])
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hMκ : Submodule.span K (Set.range v4) = D.Mκ K := by
    apply span_range_eq_of_linearIndependent_of_finrank hv4 _ (D.finrank_Mκ K hK)
      (by norm_num)
    intro i
    fin_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  -- the span containing `L · Mκ`
  let v8 : Fin 8 → HomPolyK K :=
    ![n * ĝ * ĝ, n * ĝ * h, n * h * ĝ, n * h * h,
      n' * ĝ * ĝ, n' * ĝ * h, n' * h' * ĝ, n' * h' * h]
  let W : Submodule K (HomPolyK K) := Submodule.span K (Set.range v8)
  have hv8 : ∀ i, v8 i ∈ W := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hW : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 → eval pt ℓ = 0 →
      ∀ m ∈ D.Mκ K, ℓ * m ∈ W := by
    intro ℓ hℓ hev m hm
    obtain ⟨κ₀, κ₂, hℓeq⟩ := hcoords ℓ hℓ hev
    rw [← hh] at hℓeq
    rw [← hMκ] at hm
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    have hEq : ℓ * (∑ i, c i • v4 i) =
        (κ₀ * c 0) • v8 0 + (κ₀ * c 1) • v8 1 + (κ₂ * c 0) • v8 2 +
        (κ₂ * c 1) • v8 3 + (κ₀ * c 2) • v8 4 + (κ₂ * c 2) • v8 5 +
        (κ₀ * c 3) • v8 6 + (κ₂ * c 3) • v8 7 := by
      rw [hℓeq]
      simp only [Fin.sum_univ_four, Matrix.cons_val, v4, v8, smul_eq_C_mul, map_mul]
      ring
    rw [hEq]
    repeat' apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (hv8 _)
  have hc'W := hc' W hW
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hc'W
  simp only [Fin.sum_univ_eight, Matrix.cons_val, v8, smul_eq_C_mul] at hc
  have hcconj := congrArg (conjPoly hK) hc
  simp only [map_add, map_mul, conjPoly_C, hconjĝ, conjPoly_complexifyForm, hconjh,
    hconjh', hconjn'] at hcconj
  rw [← hn'def] at hcconj
  obtain ⟨α, hα⟩ : ∃ α : HomPolyK K,
    α = C (c 0) * ĝ * ĝ + C (c 1 + c 2) * ĝ * h + C (c 3) * h * h := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : HomPolyK K, β = C (c 4) * ĝ * ĝ + C (c 5) * ĝ * h +
    C (c 6) * h' * ĝ + C (c 7) * h' * h := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α' : HomPolyK K, α' = C (realConj hK (c 0)) * ĝ * ĝ +
    C (realConj hK (c 1) + realConj hK (c 2)) * ĝ * h' +
    C (realConj hK (c 3)) * h' * h' := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : HomPolyK K, β' = C (realConj hK (c 4)) * ĝ * ĝ +
    C (realConj hK (c 5)) * ĝ * h' + C (realConj hK (c 6)) * h * ĝ +
    C (realConj hK (c 7)) * h * h' := ⟨_, rfl⟩
  have hsum1 : n * α + n' * β = complexifyForm K c' := by
    rw [← hc, hα, hβ, map_add]
    ring
  have hsum2 : n' * α' + n * β' = complexifyForm K c' := by
    rw [← hcconj, hα', hβ', map_add]
    ring
  have hδ : n * (α - β') = n' * (α' - β) := by
    linear_combination hsum1 - hsum2
  have hdvd : n ∣ α' - β :=
    (hnprime.dvd_or_dvd ⟨α - β', hδ.symm⟩).resolve_left hnn'
  obtain ⟨γ, hγ⟩ := hdvd
  have hδ' : α - β' = n' * γ := by
    apply mul_left_cancel₀ hn
    rw [hδ, hγ]
    ring
  have hα'β₂ : (α' - β).IsHomogeneous 2 := by
    rw [hα', hβ]
    refine IsHomogeneous.sub ?_ ?_
    · refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
      · exact ((hĝ₁.C_mul _).mul hĝ₁ : _)
      · exact ((hĝ₁.C_mul _).mul hh'₁ : _)
      · exact ((hh'₁.C_mul _).mul hh'₁ : _)
    · refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_
      · exact ((hĝ₁.C_mul _).mul hĝ₁ : _)
      · exact ((hĝ₁.C_mul _).mul hh₁ : _)
      · exact ((hh'₁.C_mul _).mul hĝ₁ : _)
      · exact ((hh'₁.C_mul _).mul hh₁ : _)
  have hγ₁ : γ.IsHomogeneous 1 := by
    apply isHomogeneous_of_linear_mul K hn₁ hn (d := 1)
    rw [← hγ]
    exact hα'β₂
  have hγconj : conjPoly hK γ = γ := by
    have h1 : conjPoly hK (α' - β) = α - β' := by
      rw [hα', hβ, hα, hβ']
      simp only [map_sub, map_add, map_mul, conjPoly_C, realConj_realConj, hconjĝ,
        hconjh, hconjh']
    have h2 := congrArg (conjPoly hK) hγ
    rw [h1, map_mul, hδ', ← hn'def] at h2
    exact (mul_left_cancel₀ hn'ne h2).symm
  have hevγ : eval pt γ = 0 := by
    have h0 : eval pt (α - β') = 0 := by
      rw [hα, hβ']
      simp [hevĝ, hevh]
    rw [hδ', map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hevn'pre
  obtain ⟨γ₀, hγ₀⟩ := exists_complexifyForm_eq_of_conjPoly_eq_self hK hγ₁ hγconj
  have hγ₀ker : γ₀ ∈ LinearMap.ker rho₁ := by
    rw [LinearMap.mem_ker, ← eval_complexifyForm_one, hγ₀, ← hpt]
    exact hevγ
  rw [hgKer] at hγ₀ker
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hγ₀ker
  have hγg : γ = C (algebraMap ℝ K t) * ĝ := by
    rw [← hγ₀, ← ht, map_smul, hĝ, ← algebraMap_smul K t, smul_eq_C_mul]
  have hdvdg : ĝ ∣ h * (C (c 3) * h - C (realConj hK (c 7)) * h') := by
    refine ⟨C (algebraMap ℝ K t) * n' - C (c 0) * ĝ - C (c 1 + c 2) * h +
      C (realConj hK (c 4)) * ĝ + C (realConj hK (c 5)) * h' +
      C (realConj hK (c 6)) * h, ?_⟩
    rw [hγg] at hδ'
    rw [hα, hβ'] at hδ'
    linear_combination hδ'
  have hdvdg' : ĝ ∣ C (c 3) * h - C (realConj hK (c 7)) * h' :=
    (hĝprime.dvd_or_dvd hdvdg).resolve_left hgh
  obtain ⟨μ, hμ⟩ := exists_smul_of_linear_dvd_linear hĝ₁ hĝne
    ((hh₁.C_mul _).sub (hh'₁.C_mul _)) hdvdg'
  obtain ⟨-, hc3, hc7⟩ := hindep3 (-μ) (c 3) (-(realConj hK (c 7))) (by
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← hμ]
    simp only [smul_eq_C_mul]
    ring)
  have hc7' : c 7 = 0 := by
    apply realConj_injective hK
    rw [map_zero]
    exact neg_eq_zero.mp hc7
  apply hdescent (n * (C (c 0) * ĝ + C (c 1 + c 2) * h) +
      n' * (C (c 4) * ĝ + C (c 5) * h + C (c 6) * h'))
  rw [← hsum1, hα, hβ, hc3, hc7', map_zero]
  ring

end CaseTwo

section CaseThree

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

open MvPolynomial in
/-- Case (iii): a nonreal `n` with `n · L ⊆ Mκ` vanishing at the
conjugate point either forces `g ∣ c'` or gives `g · S₁ ⊆ M`. -/
theorem CommonFactor44SyzygyData.finrank_product_le_eight_of_nonreal_obstruction_of_eval_conj_eq_zero
    (D : CommonFactor44SyzygyData) (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    {n : HomPolyK K} (hn₁ : n.IsHomogeneous 1) (hn : n ≠ 0)
    (hnonreal : ¬ ∃ (n₀ : Form 1) (κ : K), n = κ • complexifyForm K n₀)
    (hnL : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 → n * ℓ ∈ D.Mκ K)
    (hn' : MvPolynomial.eval (conjEvalPoint hK rho₁) n = 0)
    (c' : Form 3) (hc'g : ∀ q : Form 2, c' ≠ formMul D.g q)
    (hc' : ∀ W : Submodule K (HomPolyK K),
      (∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
        MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
        ∀ m ∈ D.Mκ K, ℓ * m ∈ W) → complexifyForm K c' ∈ W) :
    Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8 := by
  obtain ⟨e, he⟩ := hrho₁ 1
  obtain ⟨e₁, he₁⟩ := hrho₁ (nonrealUnit hK)
  have hg : D.g ≠ 0 := D.g_ne_zero
  have hindep : ∀ a b c : K, a • complexifyForm K D.g + b • complexifyForm K e +
      c • complexifyForm K e₁ = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
    fun a b c hab ↦ eq_zero_of_combination_eq_zero hK rho₁ hgKer he he₁ hg hab
  have hcoords : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
      ∃ κ₀ κ₂ : K, ℓ = κ₀ • complexifyForm K D.g +
        κ₂ • (complexifyForm K e₁ - nonrealUnit hK • complexifyForm K e) :=
    fun ℓ hℓ hev ↦ exists_coords_of_eval_eq_zero hK rho₁ hgKer he he₁ hℓ hev
  have hcoordsAll : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      ∃ κ₀ κ₁ κ₂ : K, ℓ = κ₀ • complexifyForm K D.g + κ₁ • complexifyForm K e +
        κ₂ • complexifyForm K e₁ :=
    fun ℓ hℓ ↦ exists_coords_of_isHomogeneous_one hK rho₁ hgKer he he₁ hℓ
  have hevĝ : MvPolynomial.eval (evalPoint rho₁) (complexifyForm K D.g) = 0 := by
    rw [eval_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer]
  have hev'ĝ : MvPolynomial.eval (conjEvalPoint hK rho₁) (complexifyForm K D.g) = 0 := by
    rw [eval_conjEvalPoint_complexifyForm_one, rho₁_g_eq_zero rho₁ hgKer, map_zero]
  have hevn : MvPolynomial.eval (evalPoint rho₁) n ≠ 0 := by
    intro hev
    obtain ⟨κ₀, hκ₀⟩ := exists_smul_g_of_eval_eq_zero_of_eval_conj_eq_zero hK rho₁
      hgKer he he₁ hn₁ hev hn'
    exact hnonreal ⟨D.g, κ₀, hκ₀⟩
  have hevn' : MvPolynomial.eval (evalPoint rho₁) (conjPoly hK n) = 0 := by
    rw [eval_evalPoint_conjPoly, hn', map_zero]
  have hev'n' : MvPolynomial.eval (conjEvalPoint hK rho₁) (conjPoly hK n) ≠ 0 := by
    rw [eval_conjEvalPoint]
    intro hzero
    apply hevn
    apply realConj_injective hK
    rw [hzero, map_zero]
  have hev'm : ∀ m : Form 2, MvPolynomial.eval (conjEvalPoint hK rho₁)
      (complexifyForm K m) = realConj hK (rho₂ m) := by
    intro m
    rw [eval_conjEvalPoint_complexifyForm, eval_complexifyForm_two rho₁ rho₂ hmul]
  have hevm : ∀ m : Form 2, MvPolynomial.eval (evalPoint rho₁)
      (complexifyForm K m) = rho₂ m := fun m ↦ eval_complexifyForm_two rho₁ rho₂ hmul m
  have hconjĝ : conjPoly hK (complexifyForm K D.g) = complexifyForm K D.g :=
    conjPoly_complexifyForm hK D.g
  have hĝ₁ : (complexifyForm K D.g).IsHomogeneous 1 := complexifyForm_isHomogeneous K D.g
  have hĝne : complexifyForm K D.g ≠ 0 := by rwa [Ne, complexifyForm_eq_zero_iff]
  have hnn' : ¬ n ∣ conjPoly hK n := not_dvd_conjPoly_of_nonreal hK hn₁ hn hnonreal
  have hgn : ¬ complexifyForm K D.g ∣ n :=
    not_complexifyForm_dvd_of_nonreal hn₁ hnonreal hg
  have hgn' : ¬ complexifyForm K D.g ∣ conjPoly hK n :=
    not_complexifyForm_dvd_conjPoly_of_nonreal hK hn₁ hnonreal hg
  have hn'₁ : (conjPoly hK n).IsHomogeneous 1 := conjPoly_isHomogeneous hK hn₁
  have hn'ne : conjPoly hK n ≠ 0 := by
    intro hzero
    apply hn
    rw [← conjPoly_conjPoly hK n, hzero, map_zero]
  have hconjn' : conjPoly hK (conjPoly hK n) = n := conjPoly_conjPoly hK n
  have hdescent : ∀ q : HomPolyK K, complexifyForm K c' = complexifyForm K D.g * q →
      False := by
    intro q hq
    obtain ⟨q₀, hq₀⟩ := exists_formMul_of_complexifyForm_dvd hK ⟨q, hq⟩
    exact hc'g q₀ hq₀
  have hrho₂ : Function.Surjective rho₂ := by
    intro z
    obtain ⟨f, hf⟩ := hrho₁ z
    exact ⟨formMul e f, by rw [hmul, he, one_mul, hf]⟩
  have hker₂ : Module.finrank ℝ (LinearMap.ker rho₂) = 4 :=
    finrank_ker_formTwoEvaluation_eq_four rho₂ hrho₂ hK
  have hlfq : Module.finrank ℝ (linearFactorQuadrics D.g) = 3 :=
    finrank_linearFactorQuadrics hg
  have hlfqker : linearFactorQuadrics D.g ≤ LinearMap.ker rho₂ :=
    linearFactorQuadrics_le_ker rho₁ rho₂ hmul (rho₁_g_eq_zero rho₁ hgKer)
  have hrealquad : ∀ p : HomPolyK K, p.IsHomogeneous 2 → conjPoly hK p = p →
      ∃ q : Form 2, complexifyForm K q = p :=
    fun p hp hc ↦ exists_complexifyForm_eq_of_conjPoly_eq_self hK hp hc
  have hMκconj : ∀ p ∈ D.Mκ K, conjPoly hK p ∈ D.Mκ K :=
    fun p hp ↦ D.conjPoly_mem_Mκ hK hp
  have hMκmem : ∀ m ∈ D.M, complexifyForm K m ∈ D.Mκ K :=
    fun m hm ↦ D.complexifyForm_mem_Mκ K hm
  have hMκdescent : ∀ m : Form 2, complexifyForm K m ∈ D.Mκ K → m ∈ D.M :=
    fun m hm ↦ D.mem_M_of_complexifyForm_mem_Mκ hK hm
  have hMκfin : Module.finrank K (D.Mκ K) = 4 := D.finrank_Mκ K hK
  have hcfm : ∀ f : Form 1, complexifyForm K (formMul D.g f) =
      complexifyForm K D.g * complexifyForm K f := fun f ↦ complexifyForm_formMul K D.g f
  have hfinal : linearFactorQuadrics D.g ≤ D.M →
      Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8 :=
    fun hle ↦ D.finrank_product_le_eight_of_linearFactor_le hg hle
  set θ := nonrealUnit hK with hθ
  set ĝ := complexifyForm K D.g with hĝ
  set ê := complexifyForm K e with hê
  set ê₁ := complexifyForm K e₁ with hê₁
  set n' := conjPoly hK n with hn'def
  set pt := evalPoint rho₁ with hpt
  set pt' := conjEvalPoint hK rho₁ with hpt'
  set Mκ := D.Mκ K with hMκ
  clear_value θ ĝ ê ê₁ n' pt pt' Mκ
  obtain ⟨h, hh⟩ : ∃ h : HomPolyK K, h = ê₁ - θ • ê := ⟨_, rfl⟩
  have hĝprime : Prime ĝ := prime_of_isHomogeneous_one hĝ₁ hĝne
  -- `L = ⟨ĝ, n'⟩`
  obtain ⟨ν₀, ν₂, hν⟩ := hcoords n' hn'₁ hevn'
  rw [← hh] at hν
  have hν₂ : ν₂ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hν
    exact hgn' ⟨C ν₀, by rw [hν, smul_eq_C_mul, mul_comm]⟩
  have hL : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 → eval pt ℓ = 0 →
      ∃ x y : K, ℓ = x • ĝ + y • n' := by
    intro ℓ hℓ hev
    obtain ⟨κ₀, κ₂, hℓ'⟩ := hcoords ℓ hℓ hev
    rw [← hh] at hℓ'
    refine ⟨κ₀ - κ₂ * ν₂⁻¹ * ν₀, κ₂ * ν₂⁻¹, ?_⟩
    have hhEq : h = ν₂⁻¹ • (n' - ν₀ • ĝ) := by
      rw [hν, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hν₂, one_smul]
    rw [hℓ', hhEq]
    simp only [smul_sub, smul_smul, sub_smul, mul_assoc]
    abel
  have hindep3 : ∀ a b c : K, a • n + b • n' + c • ĝ = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c habc
    have ha : a = 0 := by
      have := congrArg (eval pt) habc
      rw [map_add, map_add, smul_eval, smul_eval, smul_eval, hevn', hevĝ, mul_zero,
        mul_zero, add_zero, add_zero, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hevn
    rw [ha, zero_smul, zero_add] at habc
    have hb : b = 0 := by
      by_contra hb
      apply hgn'
      have habc' : c • ĝ + b • n' = 0 := by rw [add_comm]; exact habc
      have := eq_neg_inv_smul_of_add_smul_eq_zero hb habc'
      refine ⟨C (-b⁻¹ * c), ?_⟩
      rw [this, smul_smul, smul_eq_C_mul, mul_comm]
    rw [hb, zero_smul, zero_add] at habc
    exact ⟨ha, hb, (smul_eq_zero.mp habc).resolve_right hĝne⟩
  -- generators of `Mκ`
  have m1 : n * ĝ ∈ Mκ := hnL ĝ hĝ₁ hevĝ
  have m2 : n * n' ∈ Mκ := hnL n' hn'₁ hevn'
  have m3 : n' * ĝ ∈ Mκ := by
    have := hMκconj _ m1
    rwa [map_mul, hconjĝ, ← hn'def] at this
  let v3 : Fin 3 → HomPolyK K := ![n * ĝ, n' * ĝ, n * n']
  let V : Submodule K (HomPolyK K) := Submodule.span K (Set.range v3)
  have hv3 : LinearIndependent K v3 := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [Fin.sum_univ_three, Matrix.cons_val, v3] at ht
    have hc : t 2 = 0 := by
      by_contra hc
      have hdvd : ĝ ∣ n * n' := by
        refine ⟨(-(t 2)⁻¹) • (t 0 • n + t 1 • n'), ?_⟩
        have := eq_neg_inv_smul_of_add_smul_eq_zero hc ht
        rw [this]
        simp only [smul_eq_C_mul]
        ring
      rcases hĝprime.dvd_or_dvd hdvd with h | h
      · exact hgn h
      · exact hgn' h
    rw [hc, zero_smul, add_zero] at ht
    have hsplit : ĝ * (t 0 • n + t 1 • n') = 0 := by
      simp only [smul_eq_C_mul] at ht ⊢
      linear_combination ht
    have h0 := (mul_eq_zero.mp hsplit).resolve_left hĝne
    obtain ⟨h0, h1, -⟩ := hindep3 (t 0) (t 1) 0 (by rw [zero_smul, add_zero, h0])
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact hc
  have hV : Module.finrank K V = 3 := by
    rw [finrank_span_eq_card hv3, Fintype.card_fin]
  obtain ⟨m₄, hm₄M, hm₄⟩ : ∃ m₄ ∈ D.M, complexifyForm K m₄ ∉ V := by
    by_contra hcon
    push Not at hcon
    have hle : Mκ ≤ V := by
      rw [hMκ, CommonFactor44SyzygyData.Mκ]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hcon m hm
    haveI : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range v3)
    have := Submodule.finrank_mono hle
    omega
  have hm₄Mκ : complexifyForm K m₄ ∈ Mκ := hMκmem m₄ hm₄M
  let v4 : Fin 4 → HomPolyK K := ![n * ĝ, n' * ĝ, n * n', complexifyForm K m₄]
  have hv4 : LinearIndependent K v4 := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [Fin.sum_univ_four, Matrix.cons_val, v4] at ht
    have hd : t 3 = 0 := by
      by_contra hd
      apply hm₄
      rw [eq_neg_inv_smul_of_add_smul_eq_zero hd ht]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    rw [hd, zero_smul, add_zero] at ht
    have := Fintype.linearIndependent_iff.mp hv3 ![t 0, t 1, t 2] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val, v3]
      exact ht)
    intro i
    fin_cases i
    · exact this 0
    · exact this 1
    · exact this 2
    · exact hd
  have hMκeq : Submodule.span K (Set.range v4) = Mκ := by
    apply span_range_eq_of_linearIndependent_of_finrank hv4 _ hMκfin (by norm_num)
    intro i
    fin_cases i
    · exact m1
    · exact m3
    · exact m2
    · exact hm₄Mκ
  -- the space containing `L · Mκ`
  let W : Submodule K (HomPolyK K) :=
    (Ideal.span {ĝ}).restrictScalars K ⊔
      Submodule.span K {n * n' * n', n' * complexifyForm K m₄}
  have hW : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 → eval pt ℓ = 0 →
      ∀ m ∈ Mκ, ℓ * m ∈ W := by
    intro ℓ hℓ hev m hm
    obtain ⟨x, y, hℓeq⟩ := hL ℓ hℓ hev
    rw [← hMκeq] at hm
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    have hEq : ℓ * (∑ i, c i • v4 i) =
        ĝ * (x • (∑ i, c i • v4 i) + (y * c 0) • (n * n') + (y * c 1) • (n' * n')) +
        ((y * c 2) • (n * n' * n') + (y * c 3) • (n' * complexifyForm K m₄)) := by
      rw [hℓeq]
      simp only [Fin.sum_univ_four, Matrix.cons_val, v4, smul_eq_C_mul, map_mul]
      ring
    rw [hEq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [Submodule.restrictScalars_mem]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
  have hc'W := hc' W hW
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hc'W
  rw [Submodule.restrictScalars_mem] at hp
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hp
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hq
  have hc : complexifyForm K c' = ĝ * r + a • (n * n' * n') +
      b • (n' * complexifyForm K m₄) := by
    rw [← hpq, hr, ← hab, add_assoc]
  have hcconj := congrArg (conjPoly hK) hc
  simp only [map_add, map_mul, conjPoly_smul, hconjĝ, conjPoly_complexifyForm,
    hconjn'] at hcconj
  rw [← hn'def] at hcconj
  -- evaluate at the conjugate point
  have hev'1 := congrArg (eval pt') hc
  have hev'2 := congrArg (eval pt') hcconj
  simp only [map_add, smul_eval, map_mul, hev'ĝ, hn', zero_mul, mul_zero, zero_add,
    add_zero] at hev'1 hev'2
  have hprod : b * (eval pt' n' * eval pt' (complexifyForm K m₄)) = 0 := by
    linear_combination hev'2 - hev'1
  have hcases : b = 0 ∨ eval pt' (complexifyForm K m₄) = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hev'n'
      · exact Or.inr h
  rcases hcases with hb | hm₄ev
  · -- `b = 0`: `g ∣ c'`
    exfalso
    rw [hb, zero_smul, add_zero] at hc
    rw [hb, map_zero, zero_smul, add_zero] at hcconj
    have hdvd : ĝ ∣ n * n' * (realConj hK a • n - a • n') := by
      refine ⟨r - conjPoly hK r, ?_⟩
      simp only [smul_eq_C_mul] at hc hcconj ⊢
      linear_combination hc - hcconj
    have hdvd' : ĝ ∣ realConj hK a • n - a • n' := by
      rcases hĝprime.dvd_or_dvd hdvd with h | h
      · rcases hĝprime.dvd_or_dvd h with h | h
        · exact absurd h hgn
        · exact absurd h hgn'
      · exact h
    obtain ⟨μ, hμ⟩ := exists_smul_of_linear_dvd_linear hĝ₁ hĝne
      ((isHomogeneous_smul_of_isHomogeneous hn₁ _).sub
        (isHomogeneous_smul_of_isHomogeneous hn'₁ _)) hdvd'
    obtain ⟨-, ha, -⟩ := hindep3 (realConj hK a) (-a) (-μ) (by
      rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← hμ, sub_self])
    rw [neg_eq_zero] at ha
    apply hdescent r
    rw [hc, ha, zero_smul, add_zero]
  · -- `m₄(p̄t) = 0`: `g · S₁ ⊆ M`
    have hrho₂m₄ : rho₂ m₄ = 0 := by
      rw [hev'm] at hm₄ev
      apply realConj_injective hK
      rw [hm₄ev, map_zero]
    obtain ⟨q₀, hq₀⟩ := hrealquad (n * n') (hn₁.mul hn'₁) (by
      rw [map_mul, ← hn'def, hconjn', mul_comm])
    have hq₀ker : q₀ ∈ LinearMap.ker rho₂ := by
      rw [LinearMap.mem_ker, ← hevm, hq₀, map_mul, hevn', mul_zero]
    have hq₀lfq : q₀ ∉ linearFactorQuadrics D.g := by
      rintro ⟨ℓ, hℓ⟩
      have : ĝ ∣ n * n' := by
        refine ⟨complexifyForm K ℓ, ?_⟩
        rw [← hq₀, ← hℓ, formMulLeft_apply, hcfm]
      rcases hĝprime.dvd_or_dvd this with h | h
      · exact hgn h
      · exact hgn' h
    have hq₀ne : q₀ ≠ 0 := by
      rintro rfl
      exact hq₀lfq (Submodule.zero_mem _)
    have hkerEq : linearFactorQuadrics D.g ⊔ (ℝ ∙ q₀) = LinearMap.ker rho₂ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact sup_le hlfqker ((Submodule.span_singleton_le_iff_mem _ _).mpr hq₀ker)
      · have hinf : linearFactorQuadrics D.g ⊓ (ℝ ∙ q₀) = ⊥ := by
          rw [← disjoint_iff]
          exact (Submodule.disjoint_span_singleton' hq₀ne).mpr hq₀lfq
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (linearFactorQuadrics D.g) (ℝ ∙ q₀)
        rw [hinf, finrank_bot, hlfq, finrank_span_singleton hq₀ne] at h
        omega
    have hm₄ker : m₄ ∈ linearFactorQuadrics D.g ⊔ (ℝ ∙ q₀) := by
      rw [hkerEq]
      exact hrho₂m₄
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Submodule.mem_sup.mp hm₄ker
    obtain ⟨ℓ₂, hℓ₂⟩ := hp₁
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hp₂
    have hm₄eq : complexifyForm K m₄ = ĝ * complexifyForm K ℓ₂ +
        algebraMap ℝ K lam • (n * n') := by
      rw [← hp₁₂, ← hlam, ← hℓ₂, formMulLeft_apply, map_add, map_smul, hcfm, hq₀,
        algebraMap_smul]
    have hℓ₂span : ∀ x y : K, complexifyForm K ℓ₂ ≠ x • n + y • n' := by
      intro x y hxy
      apply hm₄
      have hEq : complexifyForm K m₄ = x • v3 0 + y • v3 1 + algebraMap ℝ K lam • v3 2 := by
        simp only [v3, Matrix.cons_val]
        rw [hm₄eq, hxy]
        simp only [smul_eq_C_mul]
        ring
      rw [hEq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have hgℓ₂ : ĝ * complexifyForm K ℓ₂ ∈ Mκ := by
      have := Submodule.sub_mem _ hm₄Mκ (Submodule.smul_mem _ (algebraMap ℝ K lam) m2)
      rwa [hm₄eq, add_sub_cancel_right] at this
    -- `⟨n, n', ℓ₂⟩` is the whole space of linear forms
    let u3 : Fin 3 → HomPolyK K := ![ĝ, ê, ê₁]
    have hu3 : LinearIndependent K u3 := by
      rw [Fintype.linearIndependent_iff]
      intro t ht
      simp only [Fin.sum_univ_three, Matrix.cons_val, u3] at ht
      obtain ⟨h0, h1, h2⟩ := hindep _ _ _ ht
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    let Lin : Submodule K (HomPolyK K) := Submodule.span K (Set.range u3)
    have hLin : Module.finrank K Lin = 3 := by
      rw [finrank_span_eq_card hu3, Fintype.card_fin]
    have hmemLin : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 → ℓ ∈ Lin := by
      intro ℓ hℓ
      obtain ⟨κ₀, κ₁, κ₂, hℓ'⟩ := hcoordsAll ℓ hℓ
      rw [hℓ']
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    let w3 : Fin 3 → HomPolyK K := ![n, n', complexifyForm K ℓ₂]
    have hw3 : LinearIndependent K w3 := by
      rw [Fintype.linearIndependent_iff]
      intro t ht
      simp only [Fin.sum_univ_three, Matrix.cons_val, w3] at ht
      have h2 : t 2 = 0 := by
        by_contra h2
        apply hℓ₂span (-(t 2)⁻¹ * t 0) (-(t 2)⁻¹ * t 1)
        rw [eq_neg_inv_smul_of_add_smul_eq_zero h2 ht, smul_add, smul_smul, smul_smul]
      rw [h2, zero_smul, add_zero] at ht
      obtain ⟨h0, h1, -⟩ := hindep3 (t 0) (t 1) 0 (by rw [zero_smul, add_zero, ht])
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hw3Lin : Submodule.span K (Set.range w3) = Lin := by
      apply span_range_eq_of_linearIndependent_of_finrank hw3 _ hLin (by norm_num)
      intro i
      fin_cases i
      · exact hmemLin n hn₁
      · exact hmemLin n' hn'₁
      · exact hmemLin _ (complexifyForm_isHomogeneous K ℓ₂)
    apply hfinal
    rintro _ ⟨f, rfl⟩
    show formMul D.g f ∈ D.M
    apply hMκdescent
    rw [hcfm]
    have hf : complexifyForm K f ∈ Submodule.span K (Set.range w3) := by
      rw [hw3Lin]
      exact hmemLin _ (complexifyForm_isHomogeneous K f)
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
    simp only [Fin.sum_univ_three, Matrix.cons_val, w3] at ht
    rw [← ht, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_comm ĝ n,
      mul_comm ĝ n']
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ m1)
      (Submodule.smul_mem _ _ m3)) (Submodule.smul_mem _ _ hgℓ₂)

end CaseThree

section HardLemma

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- (N2) The hard lemma: at a nonreal residue with `ker rho₁ = ℝ g`, a
nonzero linear form `n` over `K` with `n · L ⊆ Mκ` together with a real
cubic `c'`, not divisible by `g`, whose complexification lies in `L · Mκ`,
forces `dim (M · S₁) ≤ 8`. -/
theorem CommonFactor44SyzygyData.finrank_product_le_eight_of_nonreal_obstruction
    (D : CommonFactor44SyzygyData) (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    (n : HomPolyK K) (hn₁ : n.IsHomogeneous 1) (hn : n ≠ 0)
    (hnL : ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
      MvPolynomial.eval (evalPoint rho₁) ℓ = 0 → n * ℓ ∈ D.Mκ K)
    (c' : Form 3) (hc'g : ∀ q : Form 2, c' ≠ formMul D.g q)
    (hc' : complexifyForm K c' ∈ D.LMκ K rho₁) :
    Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8 := by
  have hc'' : ∀ W : Submodule K (HomPolyK K),
      (∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
        MvPolynomial.eval (evalPoint rho₁) ℓ = 0 →
        ∀ m ∈ D.Mκ K, ℓ * m ∈ W) → complexifyForm K c' ∈ W := by
    intro W hW
    have hle : D.LMκ K rho₁ ≤ W := by
      rw [CommonFactor44SyzygyData.LMκ]
      refine Submodule.mul_le.mpr ?_
      intro ℓ hℓ m hm
      rw [mem_linearFormsVanishingAt_iff] at hℓ
      exact hW ℓ hℓ.1 hℓ.2 m hm
    exact hle hc'
  by_cases hreal : ∃ (n₀ : Form 1) (κ : K), n = κ • complexifyForm K n₀
  · obtain ⟨n₀, κ, rfl⟩ := hreal
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hn (zero_smul _ _)
    have hn₀ : n₀ ≠ 0 := by
      rintro rfl
      exact hn (by rw [map_zero, smul_zero])
    apply D.finrank_product_le_eight_of_real_obstruction hK rho₁ hrho₁ hn₀
    intro ℓ hℓ hev
    have := Submodule.smul_mem _ κ⁻¹ (hnL ℓ hℓ hev)
    rwa [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hκ, one_smul] at this
  · by_cases hev : MvPolynomial.eval (conjEvalPoint hK rho₁) n = 0
    · exact D.finrank_product_le_eight_of_nonreal_obstruction_of_eval_conj_eq_zero hK
        rho₁ rho₂ hmul hrho₁ hgKer hn₁ hn hreal hnL hev c' hc'g hc''
    · exact (D.false_of_nonreal_obstruction_of_eval_conj_ne_zero hK rho₁ hrho₁ hgKer
        hn₁ hn hreal hnL hev c' hc'g hc'').elim

/-- The nonreal residue bound of the common-factor `(2,2,3)` branch: the
evaluated span of the honest linear syzygies is at least
three-dimensional over a two-dimensional residue field. -/
theorem CommonFactor44SyzygyData.three_le_finrank_evaluatedLinearSyzygySpan_of_nonreal
    (D : CommonFactor44SyzygyData) (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    3 ≤ Module.finrank K (evaluatedLinearSyzygySpan rho₁ D.u) :=
  D.three_le_finrank_evaluatedLinearSyzygySpan_of_nonreal_of_hardLemma K hK rho₁ rho₂
    hmul hrho₁ hgKer fun n hn₁ hn hnL c' hc'g hc' ↦
      D.finrank_product_le_eight_of_nonreal_obstruction hK rho₁ rho₂ hmul hrho₁ hgKer
        n hn₁ hn hnL c' hc'g hc'

end HardLemma

end TernarySextic
