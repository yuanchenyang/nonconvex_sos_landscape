import TernarySextic.TernarySexticProof.ApolarSymmetry
import TernarySextic.TernarySexticProof.SymmetricProducts
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Essential-variable reduction for a sextic functional.  We choose a
linear complement to the degree-one apolar kernel and show that every cubic
is congruent, modulo the degree-three apolar kernel, to a cubic in that
complement. -/

/-- A fixed complement to the degree-one apolar kernel. -/
def essentialLinearSpace (lambda : ApolarFunctional) :
    Submodule ℝ (Form 1) :=
  Classical.choose (leftApolarKernel lambda 1 5).exists_isCompl

theorem essentialLinearSpace_isCompl (lambda : ApolarFunctional) :
    IsCompl (leftApolarKernel lambda 1 5)
      (essentialLinearSpace lambda) :=
  Classical.choose_spec (leftApolarKernel lambda 1 5).exists_isCompl

theorem apolarKernel_sup_essentialLinearSpace (lambda : ApolarFunctional) :
    leftApolarKernel lambda 1 5 ⊔ essentialLinearSpace lambda = ⊤ :=
  (essentialLinearSpace_isCompl lambda).sup_eq_top

/-- The number of essential linear variables is the first apolar Hilbert
value. -/
theorem finrank_essentialLinearSpace (lambda : ApolarFunctional) :
    Module.finrank ℝ (essentialLinearSpace lambda) =
      apolarHilbertValue lambda 1 5 := by
  have hcompl := Submodule.finrank_add_eq_of_isCompl
    (essentialLinearSpace_isCompl lambda)
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda 1 5)
  change Module.finrank ℝ (leftApolarKernel lambda 1 5) +
      Module.finrank ℝ (essentialLinearSpace lambda) =
      Module.finrank ℝ (Form 1) at hcompl
  change apolarHilbertValue lambda 1 5 +
      Module.finrank ℝ (leftApolarKernel lambda 1 5) =
      Module.finrank ℝ (Form 1) at hrankNullity
  omega

/-- Cubics in the chosen essential linear variables. -/
def essentialCubics (lambda : ApolarFunctional) :
    Submodule ℝ (Form 3) :=
  binaryCubics (essentialLinearSpace lambda)

private def essentialTripleProduct
    (A B C : Submodule ℝ (Form 1)) : Submodule ℝ (Form 3) :=
  submoduleProduct A (submoduleProduct B C)

private theorem essentialTripleProduct_top_eq_top :
    essentialTripleProduct (⊤ : Submodule ℝ (Form 1)) ⊤ ⊤ =
      (⊤ : Submodule ℝ (Form 3)) := by
  unfold essentialTripleProduct
  rw [submoduleProduct_top_linears_eq_top,
    submoduleProduct_top_linear_quadratic_eq_top]

private theorem essentialTripleProduct_le_kernel_first
    (lambda : ApolarFunctional) (B C : Submodule ℝ (Form 1)) :
    essentialTripleProduct (leftApolarKernel lambda 1 5) B C ≤
      leftApolarKernel lambda 3 3 := by
  refine (submoduleProduct_mono le_rfl le_top).trans ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  exact formMul_mem_leftApolarKernel (xq.1 : Form 1)
    (xq.2 : Form 2) xq.1.2

private theorem essentialTripleProduct_le_kernel_middle
    (lambda : ApolarFunctional) (A C : Submodule ℝ (Form 1)) :
    essentialTripleProduct A (leftApolarKernel lambda 1 5) C ≤
      leftApolarKernel lambda 3 3 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct (leftApolarKernel lambda 1 5) C ≤
      (leftApolarKernel lambda 3 3).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have htarget : formMul (yz.1 : Form 1)
        (formMul (xq.1 : Form 1) (yz.2 : Form 1)) ∈
        leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel (yz.1 : Form 1)
        (formMul (xq.1 : Form 1) (yz.2 : Form 1)) yz.1.2
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        leftApolarKernel lambda 3 3
    have heq : formMul (xq.1 : Form 1)
        (formMul (yz.1 : Form 1) (yz.2 : Form 1)) =
        formMul (yz.1 : Form 1)
          (formMul (xq.1 : Form 1) (yz.2 : Form 1)) := by
      apply Subtype.ext
      simp [formMul]
      ring
    rw [heq]
    exact htarget
  exact hqle xq.2.2

private theorem essentialTripleProduct_le_kernel_last
    (lambda : ApolarFunctional) (A B : Submodule ℝ (Form 1)) :
    essentialTripleProduct A B (leftApolarKernel lambda 1 5) ≤
      leftApolarKernel lambda 3 3 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct B (leftApolarKernel lambda 1 5) ≤
      (leftApolarKernel lambda 3 3).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have htarget : formMul (yz.2 : Form 1)
        (formMul (xq.1 : Form 1) (yz.1 : Form 1)) ∈
        leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel (yz.2 : Form 1)
        (formMul (xq.1 : Form 1) (yz.1 : Form 1)) yz.2.2
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        leftApolarKernel lambda 3 3
    have heq : formMul (xq.1 : Form 1)
        (formMul (yz.1 : Form 1) (yz.2 : Form 1)) =
        formMul (yz.2 : Form 1)
          (formMul (xq.1 : Form 1) (yz.1 : Form 1)) := by
      apply Subtype.ext
      simp [formMul]
      ring
    rw [heq]
    exact htarget
  exact hqle xq.2.2

private theorem split_essentialTripleProduct_le
    (E W : Submodule ℝ (Form 1)) (U : Submodule ℝ (Form 3))
    (hEEE : essentialTripleProduct E E E ≤ U)
    (hEEW : essentialTripleProduct E E W ≤ U)
    (hEWE : essentialTripleProduct E W E ≤ U)
    (hEWW : essentialTripleProduct E W W ≤ U)
    (hWEE : essentialTripleProduct W E E ≤ U)
    (hWEW : essentialTripleProduct W E W ≤ U)
    (hWWE : essentialTripleProduct W W E ≤ U)
    (hWWW : essentialTripleProduct W W W ≤ U) :
    essentialTripleProduct (E ⊔ W) (E ⊔ W) (E ⊔ W) ≤ U := by
  simp only [essentialTripleProduct, submoduleProduct_sup_left,
    submoduleProduct_sup_right]
  exact sup_le
    (sup_le
      (sup_le hEEE hWEE)
      (sup_le hEWE hWWE))
    (sup_le
      (sup_le hEEW hWEW)
      (sup_le hEWW hWWW))

/-- Every cubic is a degree-three apolar-kernel element plus a cubic in the
essential linear variables. -/
theorem apolarKernel_sup_essentialCubics (lambda : ApolarFunctional) :
    leftApolarKernel lambda 3 3 ⊔ essentialCubics lambda = ⊤ := by
  let E := leftApolarKernel lambda 1 5
  let W := essentialLinearSpace lambda
  let K := leftApolarKernel lambda 3 3
  let G := essentialCubics lambda
  let U := K ⊔ G
  have hE : E ⊔ W = ⊤ := apolarKernel_sup_essentialLinearSpace lambda
  have hkernelFirst (B C : Submodule ℝ (Form 1)) :
      essentialTripleProduct E B C ≤ U :=
    (essentialTripleProduct_le_kernel_first lambda B C).trans le_sup_left
  have hkernelMiddle (A C : Submodule ℝ (Form 1)) :
      essentialTripleProduct A E C ≤ U :=
    (essentialTripleProduct_le_kernel_middle lambda A C).trans le_sup_left
  have hkernelLast (A B : Submodule ℝ (Form 1)) :
      essentialTripleProduct A B E ≤ U :=
    (essentialTripleProduct_le_kernel_last lambda A B).trans le_sup_left
  have hWWW : essentialTripleProduct W W W ≤ U := by
    change essentialCubics lambda ≤ U
    exact le_sup_right
  have htopLe : (⊤ : Submodule ℝ (Form 3)) ≤ U := by
    rw [← essentialTripleProduct_top_eq_top, ← hE]
    exact split_essentialTripleProduct_le E W U
      (hkernelFirst E E) (hkernelFirst E W)
      (hkernelLast E W) (hkernelFirst W W)
      (hkernelMiddle W E) (hkernelMiddle W W)
      (hkernelLast W W) hWWW
  exact top_unique htopLe

/-- Explicit cubic reduction modulo the apolar kernel. -/
theorem exists_essentialCubic_mod_apolarKernel
    (lambda : ApolarFunctional) (q : Form 3) :
    ∃ k g : Form 3,
      k ∈ leftApolarKernel lambda 3 3 ∧
      g ∈ essentialCubics lambda ∧ q = k + g := by
  have hq : q ∈ leftApolarKernel lambda 3 3 ⊔
      essentialCubics lambda := by
    rw [apolarKernel_sup_essentialCubics]
    simp
  rcases Submodule.mem_sup.mp hq with ⟨k, hk, g, hg, hkg⟩
  exact ⟨k, g, hk, hg, hkg.symm⟩

/-- A finite-dimensional quotient by a kernel has dimension equal to the
rank of the corresponding linear map. -/
theorem apolarHilbertValue_eq_finrank_quotient
    (lambda : ApolarFunctional) (a b : ℕ) :
    apolarHilbertValue lambda a b =
      Module.finrank ℝ (Form a ⧸ leftApolarKernel lambda a b) := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda a b)
  have hquotient := (leftApolarKernel lambda a b).finrank_quotient_add_finrank
  change apolarHilbertValue lambda a b +
      Module.finrank ℝ (leftApolarKernel lambda a b) =
      Module.finrank ℝ (Form a) at hrankNullity
  omega

/-- The middle apolar rank is bounded by the dimension of essential
cubics. -/
theorem apolarHilbertValue_three_three_le_essentialCubics
    (lambda : ApolarFunctional) :
    apolarHilbertValue lambda 3 3 ≤
      Module.finrank ℝ (essentialCubics lambda) := by
  let K := leftApolarKernel lambda 3 3
  let G := essentialCubics lambda
  let rho : G →ₗ[ℝ] Form 3 ⧸ K := K.mkQ.comp G.subtype
  have hrho : Function.Surjective rho := by
    intro qbar
    refine Submodule.Quotient.induction_on K qbar ?_
    intro q
    obtain ⟨k, g, hk, hg, hq⟩ :=
      exists_essentialCubic_mod_apolarKernel lambda q
    refine ⟨⟨g, hg⟩, ?_⟩
    apply (Submodule.Quotient.eq K).2
    change g - q ∈ K
    rw [hq]
    simpa using K.neg_mem hk
  have hrange : LinearMap.range rho = ⊤ := LinearMap.range_eq_top.mpr hrho
  have hle := LinearMap.finrank_range_le rho
  rw [hrange] at hle
  have hle' : Module.finrank ℝ (Form 3 ⧸ K) ≤
      Module.finrank ℝ G := by simpa using hle
  rw [apolarHilbertValue_eq_finrank_quotient]
  exact hle'

end TernarySextic
