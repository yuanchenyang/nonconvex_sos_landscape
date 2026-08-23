import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductCodimensionFive
import TernarySextic.TernarySexticProof.BinaryFlat22SplitVisibleProduct
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowCommonFactor

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The correction term in the flat `(2,2)` colon reduction

Suppose the factor span `L` has image of dimension `t` modulo the fixed
linear generator `e`.  Write `P = L S₁`, `A = L S₂`, and
`D = L K₂`.  If `C₃` and `C₄` are the degree-three and degree-four pieces
of the colon ideal `(J : e)`, the two quotient-by-`e` exact sequences give

`dim P = dim C₃ + (t + 1)`,

`dim A = dim C₄ + (t + 2)`.

The coupled budget is therefore controlled not just by `t`, but also by
the correction

`dim D - dim P = dim ((e P + q L) / e P)`.

The theorem below records the exact finite-dimensional calculation.  In
particular, replacing this correction by `t` is an additional assertion,
not a consequence of the two colon exact sequences.
-/

/-- The fixed-degree Hilbert value of a subspace of tagged forms. -/
def fixedDegreeHilbertValue (d : ℕ) (I : Submodule ℝ (Form d)) : ℕ :=
  Module.finrank ℝ (Form d) - Module.finrank ℝ I

@[simp] theorem fixedDegreeHilbertValue_three
    (I : Submodule ℝ (Form 3)) :
    fixedDegreeHilbertValue 3 I = 10 - Module.finrank ℝ I := by
  simp [fixedDegreeHilbertValue, finrank_form_three]

@[simp] theorem fixedDegreeHilbertValue_four
    (I : Submodule ℝ (Form 4)) :
    fixedDegreeHilbertValue 4 I = 15 - Module.finrank ℝ I := by
  simp [fixedDegreeHilbertValue, finrank_form_four]

@[simp] theorem fixedDegreeHilbertValue_five
    (I : Submodule ℝ (Form 5)) :
    fixedDegreeHilbertValue 5 I = 21 - Module.finrank ℝ I := by
  simp [fixedDegreeHilbertValue, finrank_form_five]

/-- Multiplication by the fixed nonzero linear generator embeds the whole
linear shadow `L S₁` in `L K₂` as soon as all multiples `e S₁` belong
to `K₂`.  This proves that the correction term used below is always
nonnegative in the complete-intersection application. -/
theorem finrank_linearShadow_le_quadraticProduct_of_linearMultiples
    (L : Submodule ℝ (Form 3)) (K₂ : Submodule ℝ (Form 2))
    (e : Form 1) (he : e ≠ 0)
    (heK₂ : ∀ s : Form 1, formMul e s ∈ K₂) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) ≤
      Module.finrank ℝ (submoduleProduct L K₂) := by
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let T := (formMulLeft (b := 4) e).domRestrict P
  have hTinj : Function.Injective T := by
    intro f g hfg
    apply Subtype.ext
    exact formMulLeft_injective he hfg
  have hrangeLe : LinearMap.range T ≤ submoduleProduct L K₂ := by
    rintro _ ⟨p, rfl⟩
    refine Submodule.span_induction
      (p := fun (p : Form 4) _hp ↦
        formMul e p ∈ submoduleProduct L K₂)
      ?_ ?_ ?_ ?_ p.2
    · rintro _ ⟨ls, rfl⟩
      have hmem : formMul (ls.1 : Form 3)
          (formMul e (ls.2 : Form 1)) ∈ submoduleProduct L K₂ :=
        formMul_mem_submoduleProduct ls.1.2 (heK₂ (ls.2 : Form 1))
      have hassoc : formMul e
            (formMul (ls.1 : Form 3) (ls.2 : Form 1)) =
          formMul (ls.1 : Form 3) (formMul e (ls.2 : Form 1)) := by
        apply Subtype.ext
        simp only [formMul]
        ring
      rwa [hassoc]
    · simp
    · intro x y _hx _hy hx hy
      rw [formMul_add_right]
      exact (submoduleProduct L K₂).add_mem hx hy
    · intro r x _hx hx
      rw [formMul_smul_right]
      exact (submoduleProduct L K₂).smul_mem r hx
  calc
    Module.finrank ℝ P = Module.finrank ℝ (LinearMap.range T) := by
      symm
      exact LinearMap.finrank_range_of_inj hTinj
    _ ≤ Module.finrank ℝ (submoduleProduct L K₂) :=
      Submodule.finrank_mono hrangeLe

/-- Exact corrected form of the fixed-degree colon reduction.  The
parameter `t` cancels between the two quotient-by-`e` sequences; the term
which remains is the actual growth of `D` over the embedded copy of `P`.
-/
theorem coupled_budget_iff_corrected_colon_growth
    (t : ℕ)
    (C₃ : Submodule ℝ (Form 3)) (C₄ P : Submodule ℝ (Form 4))
    (A D : Submodule ℝ (Form 5))
    (hP : Module.finrank ℝ P = Module.finrank ℝ C₃ + (t + 1))
    (hA : Module.finrank ℝ A = Module.finrank ℝ C₄ + (t + 2))
    (hPD : Module.finrank ℝ P ≤ Module.finrank ℝ D) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 3 C₃ + 1 ≤
        fixedDegreeHilbertValue 4 C₄ +
          (Module.finrank ℝ D - Module.finrank ℝ P) := by
  have hC₃ : Module.finrank ℝ C₃ ≤ 10 := by
    simpa [finrank_form_three] using C₃.finrank_le
  have hC₄ : Module.finrank ℝ C₄ ≤ 15 := by
    simpa [finrank_form_four] using C₄.finrank_le
  rw [fixedDegreeHilbertValue_three,
    fixedDegreeHilbertValue_four]
  omega

/-! There is an equivalent formulation which avoids the colon spaces
altogether.  In the complete-intersection notation, multiplication by `e`
identifies `P = L S₁` with a subspace `E` of degree five, multiplication by
`q` identifies `L` with a five-dimensional subspace `Q`, and
`D = E ⊔ Q`.  Thus, for `r = dim (E ⊓ Q)`, Grassmann gives

`dim D + r = dim P + 5`.

This intersection is the same correction seen in the preceding theorem,
expressed before taking the quotient by `e`.
-/

/-- Scalar fixed-degree form of the corrected coupled budget. -/
theorem coupled_budget_iff_degreeFive_growth_with_overlap
    (P : Submodule ℝ (Form 4)) (A D : Submodule ℝ (Form 5))
    (r : ℕ)
    (hD : Module.finrank ℝ D + r = Module.finrank ℝ P + 5) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 4 P + r ≤
        fixedDegreeHilbertValue 5 A + 4 := by
  have hP : Module.finrank ℝ P ≤ 15 := by
    simpa [finrank_form_four] using P.finrank_le
  have hA : Module.finrank ℝ A ≤ 21 := by
    simpa [finrank_form_five] using A.finrank_le
  rw [fixedDegreeHilbertValue_four,
    fixedDegreeHilbertValue_five]
  omega

/-- Submodule version of the overlap formula.  It obtains the scalar
hypothesis from the Grassmann identity for `D = E ⊔ Q`. -/
theorem coupled_budget_iff_degreeFive_growth_of_sup_decomposition
    (P : Submodule ℝ (Form 4)) (A D E Q : Submodule ℝ (Form 5))
    (hD : D = E ⊔ Q)
    (hE : Module.finrank ℝ E = Module.finrank ℝ P)
    (hQ : Module.finrank ℝ Q = 5) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 4 P + Module.finrank ℝ ↑(E ⊓ Q) ≤
        fixedDegreeHilbertValue 5 A + 4 := by
  have hGrassmann := Submodule.finrank_sup_add_finrank_inf_eq E Q
  rw [hE, hQ] at hGrassmann
  have hdim : Module.finrank ℝ D + Module.finrank ℝ ↑(E ⊓ Q) =
      Module.finrank ℝ P + 5 := by
    rw [hD]
    exact hGrassmann
  exact coupled_budget_iff_degreeFive_growth_with_overlap P A D
    (Module.finrank ℝ ↑(E ⊓ Q)) hdim

/-- The degree-five block obtained by multiplying the linear shadow of `L`
by a fixed linear form. -/
def fixedLinearShadowBlock (L : Submodule ℝ (Form 3)) (e : Form 1) :
    Submodule ℝ (Form 5) :=
  LinearMap.range ((formMulLeft (b := 4) e).domRestrict
    (submoduleProduct L (⊤ : Submodule ℝ (Form 1))))

/-- The degree-five block obtained by multiplying `L` by a fixed quadric. -/
def fixedQuadraticFactorBlock (L : Submodule ℝ (Form 3)) (q : Form 2) :
    Submodule ℝ (Form 5) :=
  LinearMap.range ((formMulRight (a := 3) q).domRestrict L)

/-- The full degree-five block divisible by a fixed linear form. -/
def fixedLinearDegreeFiveBlock (e : Form 1) : Submodule ℝ (Form 5) :=
  LinearMap.range (formMulLeft (b := 4) e)

/-- Dimension of the image of `q L` modulo all degree-five multiples of
`e`, expressed without choosing a quotient space. -/
def fixedQuadraticBlockImageModLinearDimension
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) : ℕ :=
  Module.finrank ℝ ↑(fixedQuadraticFactorBlock L q ⊔
      fixedLinearDegreeFiveBlock e) -
    Module.finrank ℝ (fixedLinearDegreeFiveBlock e)

/-- If `dim L = 5`, the overlap of `q L` with `e (L S₁)` plus the image
dimension of `q L` modulo `e S₄` is at most five.  This is the quotient-free
form of `r + t ≤ 5`. -/
theorem fixedBlocks_overlap_add_imageModLinear_le_five
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (hq : q ≠ 0) (hL : Module.finrank ℝ L = 5) :
    Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
        fixedQuadraticFactorBlock L q) +
      fixedQuadraticBlockImageModLinearDimension L e q ≤ 5 := by
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  let Z := fixedLinearDegreeFiveBlock e
  change Module.finrank ℝ ↑(E ⊓ Q) +
      (Module.finrank ℝ ↑(Q ⊔ Z) - Module.finrank ℝ Z) ≤ 5
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  have hEZ : E ≤ Z := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p : Form 4), rfl⟩
  have hinter : Module.finrank ℝ ↑(E ⊓ Q) ≤
      Module.finrank ℝ ↑(Q ⊓ Z) := by
    apply Submodule.finrank_mono
    intro f hf
    exact ⟨hf.2, hEZ hf.1⟩
  have hGrassmann := Submodule.finrank_sup_add_finrank_inf_eq Q Z
  rw [hQ] at hGrassmann
  have hZsup : Module.finrank ℝ Z ≤ Module.finrank ℝ ↑(Q ⊔ Z) :=
    Submodule.finrank_mono le_sup_right
  omega

/-- Equality in `r + t ≤ 5` means that every element of `q L` which is
divisible by `e` already belongs to `e (L S₁)`.  This is the precise
submodule form of the maximal-overlap condition. -/
theorem fixedQuadratic_inf_linearDegreeFive_le_linearShadow_of_maximalOverlap
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (hq : q ≠ 0) (hL : Module.finrank ℝ L = 5)
    (hmaximal : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
          fixedQuadraticFactorBlock L q) +
        fixedQuadraticBlockImageModLinearDimension L e q = 5) :
    fixedQuadraticFactorBlock L q ⊓ fixedLinearDegreeFiveBlock e ≤
      fixedLinearShadowBlock L e := by
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  let Z := fixedLinearDegreeFiveBlock e
  change Q ⊓ Z ≤ E
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  have hEZ : E ≤ Z := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p : Form 4), rfl⟩
  have hinfLe : E ⊓ Q ≤ Q ⊓ Z := by
    intro f hf
    exact ⟨hf.2, hEZ hf.1⟩
  have hGrassmann := Submodule.finrank_sup_add_finrank_inf_eq Q Z
  rw [hQ] at hGrassmann
  have hZsup : Module.finrank ℝ Z ≤ Module.finrank ℝ ↑(Q ⊔ Z) :=
    Submodule.finrank_mono le_sup_right
  have hdim : Module.finrank ℝ ↑(E ⊓ Q) =
      Module.finrank ℝ ↑(Q ⊓ Z) := by
    change Module.finrank ℝ ↑(E ⊓ Q) +
        (Module.finrank ℝ ↑(Q ⊔ Z) - Module.finrank ℝ Z) = 5 at hmaximal
    omega
  have heq : E ⊓ Q = Q ⊓ Z :=
    Submodule.eq_of_le_of_finrank_eq hinfLe hdim
  intro f hf
  have : f ∈ E ⊓ Q := by rw [heq]; exact hf
  exact this.1

/-- Pointwise cancellation form of maximal overlap.  If `e*a` is one of
the cubics in `L`, then maximal overlap forces the quartic `q*a` into the
linear shadow `L S₁`. -/
theorem fixedQuadratic_mul_mem_linearShadow_of_maximalOverlap
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (hmaximal : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
          fixedQuadraticFactorBlock L q) +
        fixedQuadraticBlockImageModLinearDimension L e q = 5)
    (a : Form 2) (hea : formMul e a ∈ L) :
    formMul q a ∈
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  let Z := fixedLinearDegreeFiveBlock e
  have hQE : Q ⊓ Z ≤ E := by
    exact fixedQuadratic_inf_linearDegreeFive_le_linearShadow_of_maximalOverlap
      L e q hq hL hmaximal
  have hproductQ : formMul (formMul e a) q ∈ Q := by
    exact ⟨⟨formMul e a, hea⟩, rfl⟩
  have hassoc : formMul (formMul e a) q =
      formMul e (formMul q a) := by
    apply Subtype.ext
    simp only [formMul]
    ring
  have hproductZ : formMul (formMul e a) q ∈ Z := by
    rw [hassoc]
    exact ⟨formMul q a, rfl⟩
  have hproductE := hQE ⟨hproductQ, hproductZ⟩
  obtain ⟨p, hp⟩ := hproductE
  change formMul e (p : Form 4) = formMul (formMul e a) q at hp
  have hcancel : (p : Form 4) = formMul q a := by
    apply formMulLeft_injective he
    change formMul e (p : Form 4) = formMul e (formMul q a)
    exact hp.trans hassoc
  rw [← hcancel]
  exact p.2

/-- Concrete `e L S₁ + q L` version of the overlap formula. -/
theorem coupled_budget_iff_degreeFive_growth_of_linearQuadratic_blocks
    (L : Submodule ℝ (Form 3))
    (A : Submodule ℝ (Form 5))
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5) :
    let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
    let E := fixedLinearShadowBlock L e
    let Q := fixedQuadraticFactorBlock L q
    let D := E ⊔ Q
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 4 P + Module.finrank ℝ ↑(E ⊓ Q) ≤
        fixedDegreeHilbertValue 5 A + 4 := by
  dsimp only
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  have hE : Module.finrank ℝ E = Module.finrank ℝ P := by
    apply LinearMap.finrank_range_of_inj
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective he hxy
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  exact coupled_budget_iff_degreeFive_growth_of_sup_decomposition
    P A (E ⊔ Q) E Q rfl hE hQ

/-! ## The overlap cannot fill the whole quadratic block

The following cancellation argument is independent of the low-shadow
numerics.  It supplies the useful strict inequality `r < 5`: if all of
`q L` lay in `e (L S₁)`, coprimality of `e` and `q` would make `e` a
common factor of `L`.
-/

/-- Degree-three version of descent from homogeneous divisibility. -/
theorem exists_quadraticFactor_of_homogenize_dvd
    (e : Form 1) (he : e ≠ 0) (f : Form 3)
    (hdiv : homogenizeForm e ∣ homogenizeForm f) :
    ∃ a : Form 2, f = formMul e a := by
  obtain ⟨N, hN⟩ := hdiv
  have hEne : homogenizeForm e ≠ 0 := by
    intro hzero
    apply he
    apply homogenizeForm_injective 1
    simpa using hzero
  have hNdeg : N.totalDegree ≤ 2 := by
    by_cases hNzero : N = 0
    · simp [hNzero]
    · have hFne : homogenizeForm f ≠ 0 := by
        rw [hN]
        exact mul_ne_zero hEne hNzero
      have hEdeg : (homogenizeForm e).totalDegree = 1 :=
        (homogenizeForm_isHomogeneous e).totalDegree hEne
      have hFdeg : (homogenizeForm f).totalDegree = 3 :=
        (homogenizeForm_isHomogeneous f).totalDegree hFne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hEne hNzero
      rw [← hN, hEdeg, hFdeg] at hmul
      omega
  let a : Form 2 := ⟨dehomogenizeHomPoly N,
    (totalDegree_dehomogenizeHomPoly_le N).trans hNdeg⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  have h := congrArg dehomogenizeHomPoly hN
  rw [map_mul] at h
  simpa [a] using h

/-- Coprimality and absence of a common factor prevent the whole fixed
quadratic block from being absorbed by the fixed linear-shadow block. -/
theorem fixedQuadraticFactorBlock_not_le_fixedLinearShadowBlock
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L) :
    ¬ fixedQuadraticFactorBlock L q ≤ fixedLinearShadowBlock L e := by
  intro hle
  apply hnoCommon
  refine ⟨e, he, ?_⟩
  intro f hf
  have hqf : formMul f q ∈ fixedQuadraticFactorBlock L q := by
    exact ⟨⟨f, hf⟩, rfl⟩
  obtain ⟨p, hp⟩ := hle hqf
  change formMul e (p : Form 4) = formMul f q at hp
  have hhom := congrArg (@homogenizeForm 5) hp
  have heDvdProduct : homogenizeForm e ∣
      homogenizeForm f * homogenizeForm q := by
    refine ⟨homogenizeForm (p : Form 4), ?_⟩
    simpa using hhom.symm
  have heDvdF : homogenizeForm e ∣ homogenizeForm f :=
    heq.dvd_of_dvd_mul_right heDvdProduct
  exact exists_quadraticFactor_of_homogenize_dvd e he f heDvdF

/-- Consequently the overlap `e (L S₁) ∩ q L` has dimension at most four
when `L` is five-dimensional and gcd-free. -/
theorem finrank_fixedBlocks_overlap_le_four_of_coprime_of_noCommon
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L) :
    Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) ≤ 4 := by
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  change Module.finrank ℝ ↑(E ⊓ Q) ≤ 4
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  have hnot : ¬ Q ≤ E := by
    exact fixedQuadraticFactorBlock_not_le_fixedLinearShadowBlock
      L e q he heq hnoCommon
  have hinterLe : Module.finrank ℝ ↑(E ⊓ Q) ≤ 5 := by
    calc
      Module.finrank ℝ ↑(E ⊓ Q) ≤ Module.finrank ℝ Q :=
        Submodule.finrank_mono inf_le_right
      _ = 5 := hQ
  by_contra hfour
  have hinter : Module.finrank ℝ ↑(E ⊓ Q) = 5 := by omega
  have hinfEq : E ⊓ Q = Q :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  apply hnot
  rw [← hinfEq]
  exact inf_le_left

/-- In the normalized split chart `q = x*y`, transversality of `e` to the
binary plane gives the coprimality hypothesis used above. -/
theorem homogenized_transverse_splitQuadratic_isRelPrime
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1)) :
    IsRelPrime (homogenizeForm e)
      (homogenizeForm (formMul x y)) := by
  have hex : LinearIndependent ℝ (![e, x] : Fin 2 → Form 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let c' : Fin 3 → ℝ := ![c 0, c 1, 0]
    have hc' : ∑ i : Fin 3,
        c' i • (![e, x, y] : Fin 3 → Form 1) i = 0 := by
      simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
    have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
    fin_cases j
    · exact hz 0
    · exact hz 1
  have hey : LinearIndependent ℝ (![e, y] : Fin 2 → Form 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let c' : Fin 3 → ℝ := ![c 0, 0, c 1]
    have hc' : ∑ i : Fin 3,
        c' i • (![e, x, y] : Fin 3 → Form 1) i = 0 := by
      simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
    have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
    fin_cases j
    · exact hz 0
    · exact hz 2
  rw [homogenizeForm_formMul]
  exact (homogenizedLinearPair_isRelPrime hex).mul_right
    (homogenizedLinearPair_isRelPrime hey)

/-- Split-chart specialization of the overlap bound. -/
theorem finrank_split_fixedBlocks_overlap_le_four_of_noCommon
    (L : Submodule ℝ (Form 3)) (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (hL : Module.finrank ℝ L = 5)
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L) :
    Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L (formMul x y)) ≤ 4 := by
  apply finrank_fixedBlocks_overlap_le_four_of_coprime_of_noCommon
    L e (formMul x y)
  · exact LinearIndependent.ne_zero 0 hbase
  · intro hxy
    apply LinearIndependent.ne_zero 1 hbase
    apply formMulRight_injective (LinearIndependent.ne_zero 2 hbase)
    simpa using hxy
  · exact hL
  · exact homogenized_transverse_splitQuadratic_isRelPrime e x y hbase
  · exact hnoCommon

/-! ## Exact `d = 10` endpoint

At linear-shadow dimension ten, the quartic quotient has dimension five.
Thus the standard degree-five persistence bound `dim (L S₂) ≤ 16`, together
with the strict overlap bound above, closes the coupled budget immediately.
This isolates the remaining low-shadow input from all complete-intersection
bookkeeping.
-/

/-- Sharp numerical reduction at `d = 10`.  The quotient-by-`e` estimates
are naturally written as

`5 ≤ H₅ + t` and `r + t ≤ 5`.

They imply the budget unless both are extremal.  In the maximal-overlap
case `r + t = 5`, precisely one additional dimension,
`6 ≤ H₅ + t`, closes the estimate. -/
theorem coupled_budget_of_shadow_ten_of_maximalOverlap_gain
    (P : Submodule ℝ (Form 4)) (A D : Submodule ℝ (Form 5))
    (t r : ℕ)
    (hD : Module.finrank ℝ D + r = Module.finrank ℝ P + 5)
    (hshadow : Module.finrank ℝ P = 10)
    (hquotient : 5 ≤ fixedDegreeHilbertValue 5 A + t)
    (hoverlap : r + t ≤ 5)
    (hmaximal : r + t = 5 →
      6 ≤ fixedDegreeHilbertValue 5 A + t) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 := by
  apply (coupled_budget_iff_degreeFive_growth_with_overlap
    P A D r hD).2
  have hH4 : fixedDegreeHilbertValue 4 P = 5 := by
    rw [fixedDegreeHilbertValue_four, hshadow]
  rw [hH4]
  by_cases hmax : r + t = 5
  · have hgain := hmaximal hmax
    omega
  · omega

/-- Concrete fixed-block version of the sharp maximal-overlap reduction.
The two remaining hypotheses are exactly the ordinary quotient-by-`e`
lower bound and its one-dimensional improvement in the equality case. -/
theorem coupled_budget_of_shadow_ten_of_fixedBlocks_maximalOverlap_gain
    (L : Submodule ℝ (Form 3)) (A : Submodule ℝ (Form 5))
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10)
    (hquotient : 5 ≤ fixedDegreeHilbertValue 5 A +
      fixedQuadraticBlockImageModLinearDimension L e q)
    (hmaximal : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
          fixedQuadraticFactorBlock L q) +
        fixedQuadraticBlockImageModLinearDimension L e q = 5 →
      6 ≤ fixedDegreeHilbertValue 5 A +
        fixedQuadraticBlockImageModLinearDimension L e q) :
    Module.finrank ℝ A ≤ Module.finrank ℝ
        ↑(fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q) + 5 := by
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  let D := E ⊔ Q
  let t := fixedQuadraticBlockImageModLinearDimension L e q
  let r := Module.finrank ℝ ↑(E ⊓ Q)
  have hE : Module.finrank ℝ E = Module.finrank ℝ P := by
    apply LinearMap.finrank_range_of_inj
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective he hxy
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  have hD : Module.finrank ℝ D + r = Module.finrank ℝ P + 5 := by
    have hGrassmann := Submodule.finrank_sup_add_finrank_inf_eq E Q
    rw [hE, hQ] at hGrassmann
    exact hGrassmann
  have hoverlap : r + t ≤ 5 := by
    exact fixedBlocks_overlap_add_imageModLinear_le_five L e q hq hL
  apply coupled_budget_of_shadow_ten_of_maximalOverlap_gain
    P A D t r hD
  · exact hshadow
  · exact hquotient
  · exact hoverlap
  · exact hmaximal

/-- The pure five-cubic persistence statement needed in the `d = 10`
branch.  It is deliberately independent of the flat complete intersection. -/
def HasGcdFreeFiveCubicShadowTenPersistence : Prop :=
  ∀ L : Submodule ℝ (Form 3),
    Module.finrank ℝ L = 5 →
    ¬ CubicSubspaceHasCommonLinearFactor L →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10 →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16

/-- A ten-dimensional linear shadow, degree-five persistence, and the
coprime complete-intersection presentation imply the desired budget. -/
theorem coupled_budget_of_shadow_ten_of_degreeFive_persistence
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10)
    (hpersist : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
      Module.finrank ℝ
        ↑(fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q) + 5 := by
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let A := submoduleProduct L (⊤ : Submodule ℝ (Form 2))
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  have hoverlap : Module.finrank ℝ ↑(E ⊓ Q) ≤ 4 := by
    exact finrank_fixedBlocks_overlap_le_four_of_coprime_of_noCommon
      L e q he hq hL heq hnoCommon
  apply (coupled_budget_iff_degreeFive_growth_of_linearQuadratic_blocks
    L A e q he hq hL).2
  change fixedDegreeHilbertValue 4 P + Module.finrank ℝ ↑(E ⊓ Q) ≤
    fixedDegreeHilbertValue 5 A + 4
  have hAambient : Module.finrank ℝ A ≤ 21 := by
    simpa [finrank_form_five] using A.finrank_le
  rw [fixedDegreeHilbertValue_four, fixedDegreeHilbertValue_five]
  change (15 - Module.finrank ℝ P) + Module.finrank ℝ ↑(E ⊓ Q) ≤
    (21 - Module.finrank ℝ A) + 4
  change Module.finrank ℝ P = 10 at hshadow
  change Module.finrank ℝ A ≤ 16 at hpersist
  omega

/-- Predicate-packaged form: the sole generic persistence statement closes
every gcd-free, coprime `d = 10` block. -/
theorem coupled_budget_of_shadow_ten
    (hpersist : HasGcdFreeFiveCubicShadowTenPersistence)
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
      Module.finrank ℝ
        ↑(fixedLinearShadowBlock L e ⊔ fixedQuadraticFactorBlock L q) + 5 := by
  apply coupled_budget_of_shadow_ten_of_degreeFive_persistence
    L e q he hq hL heq hnoCommon hshadow
  exact hpersist L hL hnoCommon hshadow

/-- Normalized split-chart form of the preceding endpoint. -/
theorem coupled_budget_of_split_shadow_ten
    (hpersist : HasGcdFreeFiveCubicShadowTenPersistence)
    (L : Submodule ℝ (Form 3)) (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (hL : Module.finrank ℝ L = 5)
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
      Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊔
        fixedQuadraticFactorBlock L (formMul x y)) + 5 := by
  apply coupled_budget_of_shadow_ten hpersist L e (formMul x y)
  · exact LinearIndependent.ne_zero 0 hbase
  · intro hxy
    apply LinearIndependent.ne_zero 1 hbase
    apply formMulRight_injective (LinearIndependent.ne_zero 2 hbase)
    simpa using hxy
  · exact hL
  · exact homogenized_transverse_splitQuadratic_isRelPrime e x y hbase
  · exact hnoCommon
  · exact hshadow

/-- The proposed `t`-only reduction is valid once one separately proves
that the kernel product grows over the linear shadow by exactly `t`.
This equality is the missing structural input in the naïve reduction. -/
theorem coupled_budget_iff_colon_growth_of_kernelProduct_growth_eq
    (t : ℕ)
    (C₃ : Submodule ℝ (Form 3)) (C₄ P : Submodule ℝ (Form 4))
    (A D : Submodule ℝ (Form 5))
    (hP : Module.finrank ℝ P = Module.finrank ℝ C₃ + (t + 1))
    (hA : Module.finrank ℝ A = Module.finrank ℝ C₄ + (t + 2))
    (hD : Module.finrank ℝ D = Module.finrank ℝ P + t) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 3 C₃ + 1 ≤
        fixedDegreeHilbertValue 4 C₄ + t := by
  have hPD : Module.finrank ℝ P ≤ Module.finrank ℝ D := by
    omega
  rw [coupled_budget_iff_corrected_colon_growth t C₃ C₄ P A D
      hP hA hPD,
    hD]
  omega

/-- Specialization to the reported `t = 1` branch.  Notice that the
Hilbert monotonicity conclusion follows only after the extra equality
`dim D = dim P + 1` has been supplied. -/
theorem coupled_budget_iff_colon_monotonicity_of_tOne_growth_eq
    (C₃ : Submodule ℝ (Form 3)) (C₄ P : Submodule ℝ (Form 4))
    (A D : Submodule ℝ (Form 5))
    (hP : Module.finrank ℝ P = Module.finrank ℝ C₃ + 2)
    (hA : Module.finrank ℝ A = Module.finrank ℝ C₄ + 3)
    (hD : Module.finrank ℝ D = Module.finrank ℝ P + 1) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 ↔
      fixedDegreeHilbertValue 3 C₃ ≤
        fixedDegreeHilbertValue 4 C₄ := by
  have h := coupled_budget_iff_colon_growth_of_kernelProduct_growth_eq
    1 C₃ C₄ P A D (by omega) (by omega) hD
  omega

/-- Numerical profile of the monomial obstruction to deleting the
correction term.  It is realized by

`e = x`, `q = y²`, `L = span{x z², x y z, x² z, x³, y³}`.

Here `t = 1`, `dim P = 11`, `dim D = 14`, the colon Hilbert values are
`H₃ = 1`, `H₄ = 0`, and nevertheless the original coupled budget is
true (`18 ≤ 14 + 5`).  Thus the correction is three rather than one. -/
theorem tOne_numerical_profile_has_budget_but_not_colon_monotonicity :
    18 ≤ 14 + 5 ∧ ¬ (1 ≤ 0) ∧ 14 - 11 = 3 := by
  omega

end TernarySextic
