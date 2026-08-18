import TernarySextic.TernarySexticProof.EssentialRankBounds
import TernarySextic.TernarySexticProof.GcdFreeRankCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Low-essential-rank apolar structure.  The first endpoint below closes
the maximal binary middle-rank case: its entire cubic apolar kernel has one
fixed linear factor, so it cannot occur in the independent gcd-free branch.
-/

/-- Quadrics in the chosen essential linear variables. -/
def essentialQuadrics (lambda : ApolarFunctional) :
    Submodule ℝ (Form 2) :=
  binaryQuadrics (essentialLinearSpace lambda)

private theorem binaryQuadraticProduct_le_kernel_first
    (lambda : ApolarFunctional) (W : Submodule ℝ (Form 1)) :
    submoduleProduct (leftApolarKernel lambda 1 5) W ≤
      leftApolarKernel lambda 2 4 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xy, rfl⟩
  exact formMul_mem_leftApolarKernel (xy.1 : Form 1)
    (xy.2 : Form 1) xy.1.2

private theorem binaryQuadraticProduct_le_kernel_second
    (lambda : ApolarFunctional) (W : Submodule ℝ (Form 1)) :
    submoduleProduct W (leftApolarKernel lambda 1 5) ≤
      leftApolarKernel lambda 2 4 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xy, rfl⟩
  have htarget : formMul (xy.2 : Form 1) (xy.1 : Form 1) ∈
      leftApolarKernel lambda 2 4 :=
    formMul_mem_leftApolarKernel (xy.2 : Form 1)
      (xy.1 : Form 1) xy.2.2
  have heq : formMul (xy.1 : Form 1) (xy.2 : Form 1) =
      formMul (xy.2 : Form 1) (xy.1 : Form 1) := by
    apply Subtype.ext
    exact formMul_comm (xy.1 : Form 1) (xy.2 : Form 1)
  change formMul (xy.1 : Form 1) (xy.2 : Form 1) ∈
    leftApolarKernel lambda 2 4
  rw [heq]
  exact htarget

/-- Every quadratic is congruent modulo the degree-two apolar kernel to a
quadratic in the essential variables. -/
theorem apolarKernel_sup_essentialQuadrics (lambda : ApolarFunctional) :
    leftApolarKernel lambda 2 4 ⊔ essentialQuadrics lambda = ⊤ := by
  let E := leftApolarKernel lambda 1 5
  let W := essentialLinearSpace lambda
  let K := leftApolarKernel lambda 2 4
  let G := essentialQuadrics lambda
  let U := K ⊔ G
  have hEW : E ⊔ W = ⊤ := apolarKernel_sup_essentialLinearSpace lambda
  have hEE : submoduleProduct E E ≤ U :=
    (binaryQuadraticProduct_le_kernel_first lambda E).trans le_sup_left
  have hEW' : submoduleProduct E W ≤ U :=
    (binaryQuadraticProduct_le_kernel_first lambda W).trans le_sup_left
  have hWE : submoduleProduct W E ≤ U :=
    (binaryQuadraticProduct_le_kernel_second lambda W).trans le_sup_left
  have hWW : submoduleProduct W W ≤ U := by
    change essentialQuadrics lambda ≤ U
    exact le_sup_right
  have htopLe : (⊤ : Submodule ℝ (Form 2)) ≤ U := by
    rw [← submoduleProduct_top_linears_eq_top, ← hEW]
    simp only [submoduleProduct_sup_left, submoduleProduct_sup_right]
    exact sup_le (sup_le hEE hWE) (sup_le hEW' hWW)
  exact top_unique htopLe

/-- Binary quadratic elements annihilated by the sextic functional. -/
def binaryQuadraticApolarKernel (lambda : ApolarFunctional) :
    Submodule ℝ (Form 2) :=
  essentialQuadrics lambda ⊓ leftApolarKernel lambda 2 4

/-- Binary cubic elements annihilated by the sextic functional. -/
def binaryCubicApolarKernel (lambda : ApolarFunctional) :
    Submodule ℝ (Form 3) :=
  essentialCubics lambda ⊓ leftApolarKernel lambda 3 3

/-- Exact rank-nullity inside the essential binary quadratic space. -/
theorem hilbert_two_add_finrank_binaryQuadraticApolarKernel
    (lambda : ApolarFunctional) :
    apolarHilbertValue lambda 2 4 +
      Module.finrank ℝ (binaryQuadraticApolarKernel lambda) =
      Module.finrank ℝ (essentialQuadrics lambda) := by
  have hsup : leftApolarKernel lambda 2 4 ⊔
      essentialQuadrics lambda = ⊤ :=
    apolarKernel_sup_essentialQuadrics lambda
  have hdimSupInf := Submodule.finrank_sup_add_finrank_inf_eq
    (leftApolarKernel lambda 2 4) (essentialQuadrics lambda)
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 2 4)
  change apolarHilbertValue lambda 2 4 +
      Module.finrank ℝ (leftApolarKernel lambda 2 4) =
      Module.finrank ℝ (Form 2) at hrankNullity
  rw [hsup] at hdimSupInf
  have hdimSupInf' : Module.finrank ℝ (Form 2) +
      Module.finrank ℝ
        (leftApolarKernel lambda 2 4 ⊓ essentialQuadrics lambda :
          Submodule ℝ (Form 2)) =
      Module.finrank ℝ (leftApolarKernel lambda 2 4) +
        Module.finrank ℝ (essentialQuadrics lambda) := by
    simpa using hdimSupInf
  have hinter : leftApolarKernel lambda 2 4 ⊓ essentialQuadrics lambda =
      binaryQuadraticApolarKernel lambda := by
    rw [inf_comm]
    rfl
  rw [hinter] at hdimSupInf'
  omega

/-- Exact rank-nullity inside the essential binary cubic space. -/
theorem hilbert_three_add_finrank_binaryCubicApolarKernel
    (lambda : ApolarFunctional) :
    apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (binaryCubicApolarKernel lambda) =
      Module.finrank ℝ (essentialCubics lambda) := by
  have hsup : leftApolarKernel lambda 3 3 ⊔
      essentialCubics lambda = ⊤ :=
    apolarKernel_sup_essentialCubics lambda
  have hdimSupInf := Submodule.finrank_sup_add_finrank_inf_eq
    (leftApolarKernel lambda 3 3) (essentialCubics lambda)
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 3 3)
  change apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) =
      Module.finrank ℝ (Form 3) at hrankNullity
  rw [hsup] at hdimSupInf
  have hdimSupInf' : Module.finrank ℝ (Form 3) +
      Module.finrank ℝ
        (leftApolarKernel lambda 3 3 ⊓ essentialCubics lambda :
          Submodule ℝ (Form 3)) =
      Module.finrank ℝ (leftApolarKernel lambda 3 3) +
        Module.finrank ℝ (essentialCubics lambda) := by
    simpa using hdimSupInf
  have hinter : leftApolarKernel lambda 3 3 ⊓ essentialCubics lambda =
      binaryCubicApolarKernel lambda := by
    rw [inf_comm]
    rfl
  rw [hinter] at hdimSupInf'
  omega

theorem submoduleProduct_binaryQuadraticKernel_essential_le_cubicKernel
    (lambda : ApolarFunctional) :
    submoduleProduct (binaryQuadraticApolarKernel lambda)
      (essentialLinearSpace lambda) ≤ binaryCubicApolarKernel lambda := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨fx, rfl⟩
  constructor
  · have htarget := formMul_mem_binaryCubics fx.2.2 fx.1.2.1
    change formMul (fx.1 : Form 2) (fx.2 : Form 1) ∈
      essentialCubics lambda
    have heq : formMul (fx.1 : Form 2) (fx.2 : Form 1) =
        formMul (fx.2 : Form 1) (fx.1 : Form 2) := by
      apply Subtype.ext
      exact formMul_comm (fx.1 : Form 2) (fx.2 : Form 1)
    rw [heq]
    exact htarget
  · exact formMul_mem_leftApolarKernel (fx.1 : Form 2)
      (fx.2 : Form 1) fx.1.2.2

/-- Multiplication by one binary quadratic apolar element, with codomain
restricted to the binary cubic apolar kernel. -/
def binaryQuadraticKernelMul
    (lambda : ApolarFunctional)
    (f : binaryQuadraticApolarKernel lambda) :
    essentialLinearSpace lambda →ₗ[ℝ]
      binaryCubicApolarKernel lambda where
  toFun x := ⟨formMul (f : Form 2) (x : Form 1), by
    exact submoduleProduct_binaryQuadraticKernel_essential_le_cubicKernel
      lambda (formMul_mem_submoduleProduct f.2 x.2)⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    simp [formMul, mul_add]
  map_smul' := by
    intro r x
    apply Subtype.ext
    apply Subtype.ext
    simp [formMul, MvPolynomial.smul_eq_C_mul]
    ring

theorem binaryQuadraticKernelMul_injective
    (lambda : ApolarFunctional)
    (f : binaryQuadraticApolarKernel lambda)
    (hf : (f : Form 2) ≠ 0) :
    Function.Injective (binaryQuadraticKernelMul lambda f) := by
  intro x y hxy
  apply Subtype.ext
  apply formMulLeft_injective hf
  exact congrArg Subtype.val hxy

/-- A nonzero binary quadratic apolar relation generates two independent
cubic apolar relations when there are two essential variables. -/
theorem two_le_finrank_binaryCubicKernel_of_quadraticKernel_ne_bot
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (hne : binaryQuadraticApolarKernel lambda ≠ ⊥) :
    2 ≤ Module.finrank ℝ (binaryCubicApolarKernel lambda) := by
  obtain ⟨f, _hfmem, hfne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hne
  let fK : binaryQuadraticApolarKernel lambda := ⟨f, _hfmem⟩
  have hfK : (fK : Form 2) ≠ 0 := by
    intro hz
    exact hfne hz
  have hinj : Function.Injective (binaryQuadraticKernelMul lambda fK) :=
    binaryQuadraticKernelMul_injective lambda fK hfK
  have hdimLe := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_essentialLinearSpace, h1] at hdimLe
  exact hdimLe

/-- Cubics generated by the degree-one apolar kernel. -/
def linearApolarProductSpace (lambda : ApolarFunctional) :
    Submodule ℝ (Form 3) :=
  submoduleProduct (leftApolarKernel lambda 1 5)
    (⊤ : Submodule ℝ (Form 2))

theorem linearApolarProductSpace_le_degreeThreeKernel
    (lambda : ApolarFunctional) :
    linearApolarProductSpace lambda ≤ leftApolarKernel lambda 3 3 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  exact formMul_mem_leftApolarKernel (xq.1 : Form 1)
    (xq.2 : Form 2) xq.1.2

theorem finrank_degreeOneApolarKernel_of_hilbert_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (leftApolarKernel lambda 1 5) = 1 := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 1 5)
  change apolarHilbertValue lambda 1 5 +
      Module.finrank ℝ (leftApolarKernel lambda 1 5) =
      Module.finrank ℝ (Form 1) at hrankNullity
  rw [h1, finrank_form_one] at hrankNullity
  omega

theorem finrank_degreeThreeApolarKernel_of_hilbert_eq_four
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 4) :
    Module.finrank ℝ (leftApolarKernel lambda 3 3) = 6 := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 3 3)
  change apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) =
      Module.finrank ℝ (Form 3) at hrankNullity
  rw [h3, finrank_form_three] at hrankNullity
  omega

private theorem exists_nonzero_spanning_degreeOneKernel_of_hilbert_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    ∃ ell : Form 1, ell ≠ 0 ∧
      leftApolarKernel lambda 1 5 = ℝ ∙ ell := by
  let K := leftApolarKernel lambda 1 5
  have hdim : Module.finrank ℝ K = 1 :=
    finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1
  have hKne : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hdim
    simp at hdim
  obtain ⟨ell, hellK, hell⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hKne
  refine ⟨ell, hell, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl
    exact hellK
  · rw [finrank_span_singleton hell]
    simpa [K] using hdim.symm

/-- For binary essential dimension and maximal middle rank, the cubic
apolar kernel is exactly all multiples of its unique linear generator. -/
theorem degreeThreeApolarKernel_eq_fixedFactor_of_h1_two_h3_four
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 4) :
    ∃ ell : Form 1, ell ≠ 0 ∧
      leftApolarKernel lambda 3 3 =
        LinearMap.range (formMulLeft (b := 2) ell) := by
  obtain ⟨ell, hell, hK1⟩ :=
    exists_nonzero_spanning_degreeOneKernel_of_hilbert_eq_two lambda h1
  refine ⟨ell, hell, ?_⟩
  have hprod : linearApolarProductSpace lambda =
      LinearMap.range (formMulLeft (b := 2) ell) := by
    unfold linearApolarProductSpace
    rw [hK1]
    exact submoduleProduct_span_singleton_top_eq_range ell
  have hle : LinearMap.range (formMulLeft (b := 2) ell) ≤
      leftApolarKernel lambda 3 3 := by
    rw [← hprod]
    exact linearApolarProductSpace_le_degreeThreeKernel lambda
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearMap.finrank_range_of_inj (formMulLeft_injective hell),
    finrank_form_two,
    finrank_degreeThreeApolarKernel_of_hilbert_eq_four lambda h3]

/-- If the residual has two essential variables and middle rank four, every
first-order-critical factor has the same nonzero linear factor. -/
theorem factorCubicsHaveCommonLinearFactor_of_h1_two_rank_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 4) :
    FactorCubicsHaveCommonLinearFactor u := by
  classical
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 4 := by
    rw [apolarHilbertValue_eq_finrank_range,
      ← catalecticantMap_eq_apolarPairingAt]
    exact hrank
  obtain ⟨ell, hell, hK3⟩ :=
    degreeThreeApolarKernel_eq_fixedFactor_of_h1_two_h3_four
      (residualFunctional B p u) h1 h3
  have hiK : ∀ i : Fin 5,
      (⟨u i, hu i⟩ : Form 3) ∈
        leftApolarKernel (residualFunctional B p u) 3 3 := by
    intro i
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩)
  have hex : ∀ i : Fin 5, ∃ a : Form 2,
      formMul ell a = (⟨u i, hu i⟩ : Form 3) := by
    intro i
    rw [hK3] at hiK
    exact hiK i
  choose a ha using hex
  refine ⟨ell, a, ?_, ?_⟩
  · intro hellzero
    apply hell
    exact Subtype.ext hellzero
  · intro i
    exact congrArg Subtype.val (ha i).symm

/-- Consequently, the binary `h₃=4` case is impossible in the gcd-free
branch. -/
theorem false_of_gcdFree_h1_two_rank_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hfactor : ¬ FactorCubicsHaveCommonLinearFactor u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 4) : False := by
  exact hfactor
    (factorCubicsHaveCommonLinearFactor_of_h1_two_rank_four
      hu hfocp h1 hrank)

end TernarySextic
