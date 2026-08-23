import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyCodimension
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # The conormal form of the flat `(2,2)` product bound

The remaining rank-two inequality is equivalent to five independent flat
quadratic-syzygy classes.  There is also a sharper commutative-algebra
decomposition.  Put `K_d = I_lambda,d` and let `L` be the factor-cubic span.
The full product is contained in `K_5`, while the invisible product is
contained in

`L S_2 cap (K_2 K_3)`.

Consequently codimension five follows from the two standard conormal facts

`codim_{K_5}(K_2 K_3) <= 4`,

`dim (L S_2 cap K_2 K_3) <= dim (L K_2) + 1`.

The second line is precisely the single degree-five saturation defect left
by the regularity argument in the blueprint; it is strictly smaller than
the original ten-coordinate product statement.
-/

/-- The global codimension-five inequality is exactly the assertion that
the flat quadratic-syzygy class space has dimension at least five. -/
theorem quadraticProduct_codim_le_five_iff_five_le_flatQuadraticSyzygyClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2) :
    (Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5) ↔
      5 ≤ Module.finrank ℝ
        (flatQuadraticSyzygyClassSpace hflat u hu) := by
  have hid :=
    finrank_flatQuadraticSyzygyClassSpace_add_fullProduct_eq
      hu ell hflat h2
  omega

/-- The degree-five square of the positive-degree flat apolar kernel. -/
def flat22QuadraticCubicKernelProduct
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Submodule ℝ (Form 5) :=
  submoduleProduct (LinearMap.ker (flatRhoTwo hflat))
    (leftApolarKernel lambda 3 3)

/-- The fixed complete-intersection conormal count in degree five. -/
def HasFlat22QuadraticCubicKernelProductConormalFour
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) : Prop :=
  Module.finrank ℝ (leftApolarKernel lambda 5 1) ≤
    Module.finrank ℝ (flat22QuadraticCubicKernelProduct hflat) + 4

/-- Uniform fixed-CI form of the conormal count. -/
def HasFlat22QuadraticCubicKernelProductConormalFourTheorem : Prop :=
  ∀ (lambda : ApolarFunctional) (ell : Form 1)
    (hflat : IsFlatLefschetzForm lambda ell),
    apolarHilbertValue lambda 1 5 = 2 →
    apolarHilbertValue lambda 2 4 = 2 →
    HasFlat22QuadraticCubicKernelProductConormalFour hflat

/-- A useful sufficient factor-dependent condition: after intersecting the
full product with the square of the CI kernel, at most one new degree-five
direction remains beyond the visibly generated product.  This bound is not
claimed unconditionally; the sharp endpoint below keeps the tradeoff with
the conormal image. -/
def HasFlat22QuadraticKernelProductSaturationDefectOne
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  Module.finrank ℝ ↑(
      LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊓
        flat22QuadraticCubicKernelProduct hflat) ≤
    Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 1

/-- In flat `(2,2)`, the degree-three apolar kernel has no new generator in
degree four: its linear shadow is the whole quartic apolar kernel.  This is
the Macaulay-growth half of the fixed conormal calculation. -/
theorem degreeThreeApolarKernel_product_linears_eq_degreeFour_of_flat22
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    submoduleProduct (leftApolarKernel lambda 3 3)
        (⊤ : Submodule ℝ (Form 1)) =
      leftApolarKernel lambda 4 2 := by
  let K3 := leftApolarKernel lambda 3 3
  let K4 := leftApolarKernel lambda 4 2
  have hle : submoduleProduct K3
      (⊤ : Submodule ℝ (Form 1)) ≤ K4 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨fg, rfl⟩
    exact formMul_mem_leftApolarKernel
      (fg.1 : Form 3) (fg.2 : Form 1) fg.1.2
  have hK3dim : Module.finrank ℝ K3 = 8 := by
    have hdim := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 3 3 + Module.finrank ℝ K3 =
      Module.finrank ℝ (Form 3) at hdim
    rw [h3, finrank_form_three] at hdim
    omega
  have hprodLower : 13 ≤ Module.finrank ℝ
      (submoduleProduct K3 (⊤ : Submodule ℝ (Form 1))) :=
    finrank_submoduleProduct_cubic_linears_ge_thirteen_of_finrank_eight
      K3 hK3dim
  have hK4dim : Module.finrank ℝ K4 = 13 := by
    have hdim := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 4 2 + Module.finrank ℝ K4 =
      Module.finrank ℝ (Form 4) at hdim
    rw [apolarHilbertValue_comm lambda 4 2, h2,
      finrank_form_four] at hdim
    omega
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hupper := Submodule.finrank_mono hle
  have hprodEq : Module.finrank ℝ
      (submoduleProduct K3 (⊤ : Submodule ℝ (Form 1))) = 13 := by
    rw [hK4dim] at hupper
    omega
  rw [hprodEq, hK4dim]

/-- The product of the linear and quartic apolar kernels lies in the
degree-five square `K_2 K_3`.  Combined with the preceding growth equality,
this supplies the thirteen-dimensional fixed-factor part of the conormal
space. -/
theorem linearQuarticApolarProduct_le_flat22QuadraticCubicKernelProduct
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    submoduleProduct (leftApolarKernel lambda 1 5)
        (leftApolarKernel lambda 4 2) ≤
      flat22QuadraticCubicKernelProduct hflat := by
  have hK4 :=
    degreeThreeApolarKernel_product_linears_eq_degreeFour_of_flat22
      lambda h2 h3
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ef, rfl⟩
  have hf : (ef.2 : Form 4) ∈ submoduleProduct
      (leftApolarKernel lambda 3 3) (⊤ : Submodule ℝ (Form 1)) := by
    rw [hK4]
    exact ef.2.2
  refine Submodule.span_induction
    (p := fun (f : Form 4) _hf ↦ formMul (ef.1 : Form 1) f ∈
      flat22QuadraticCubicKernelProduct hflat)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨kl, rfl⟩
    have helK2 : formMul (ef.1 : Form 1) (kl.2 : Form 1) ∈
        LinearMap.ker (flatRhoTwo hflat) := by
      rw [LinearMap.mem_ker]
      exact (flatRhoTwo_eq_zero_iff hflat _).2
        (formMul_mem_leftApolarKernel
          (ef.1 : Form 1) (kl.2 : Form 1) ef.1.2)
    have hassoc :
        formMul (ef.1 : Form 1)
            (formMul (kl.1 : Form 3) (kl.2 : Form 1)) =
          formMul (formMul (ef.1 : Form 1) (kl.2 : Form 1))
            (kl.1 : Form 3) := by
      apply Subtype.ext
      simp only [formMul]
      ring
    rw [hassoc]
    exact formMul_mem_submoduleProduct helK2 kl.1.2
  · change formMul (ef.1 : Form 1) (0 : Form 4) ∈
      flat22QuadraticCubicKernelProduct hflat
    rw [formMul_zero_right]
    exact Submodule.zero_mem _
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_right]
    exact Submodule.add_mem _ hfmem hgmem
  · intro r f _hf hfmem
    rw [formMul_smul_right]
    exact Submodule.smul_mem _ r hfmem

/-- The fixed-factor part already gives thirteen independent directions in
`K_2 K_3`; only the two transverse binary directions are needed to finish
the conormal codimension-four count. -/
theorem thirteen_le_finrank_flat22QuadraticCubicKernelProduct
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    13 ≤ Module.finrank ℝ
      (flat22QuadraticCubicKernelProduct hflat) := by
  let K1 := leftApolarKernel lambda 1 5
  let K4 := leftApolarKernel lambda 4 2
  let P := submoduleProduct K1 K4
  have hK1dim : Module.finrank ℝ K1 = 1 :=
    finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1
  have hK1ne : K1 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK1dim
    omega
  obtain ⟨e, heK1, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1ne
  let T := (formMulLeft (b := 4) e).domRestrict K4
  have hTin : Function.Injective T := by
    intro f g hfg
    apply Subtype.ext
    exact formMulLeft_injective he hfg
  have hTrangeDim : Module.finrank ℝ (LinearMap.range T) = 13 := by
    rw [LinearMap.finrank_range_of_inj hTin]
    have hdim := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 4 2 + Module.finrank ℝ K4 =
      Module.finrank ℝ (Form 4) at hdim
    rw [apolarHilbertValue_comm lambda 4 2, h2,
      finrank_form_four] at hdim
    omega
  have hTrangeLe : LinearMap.range T ≤ P := by
    rintro _ ⟨f, rfl⟩
    exact formMul_mem_submoduleProduct heK1 f.2
  have hPdim : 13 ≤ Module.finrank ℝ P := by
    rw [← hTrangeDim]
    exact Submodule.finrank_mono hTrangeLe
  exact hPdim.trans (Submodule.finrank_mono
    (linearQuarticApolarProduct_le_flat22QuadraticCubicKernelProduct
      hflat h2 h3))

/-- Generic dimension bookkeeping behind the conormal reduction. -/
theorem finrank_le_add_five_of_conormal_four_of_saturation_one
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (A B C K : Submodule ℝ V)
    (hB : B ≤ A ⊓ C) (hA : A ≤ K) (hC : C ≤ K)
    (hconormal : Module.finrank ℝ K ≤ Module.finrank ℝ C + 4)
    (hsaturation : Module.finrank ℝ ↑(A ⊓ C) ≤
      Module.finrank ℝ B + 1) :
    Module.finrank ℝ A ≤ Module.finrank ℝ B + 5 := by
  have hsup : A ⊔ C ≤ K := sup_le hA hC
  have hsupDim : Module.finrank ℝ ↑(A ⊔ C) ≤
      Module.finrank ℝ K := Submodule.finrank_mono hsup
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A C
  have hBdim : Module.finrank ℝ B ≤
      Module.finrank ℝ ↑(A ⊓ C) := Submodule.finrank_mono hB
  omega

/-- Exact Grassmann decomposition of a relative codimension into its image
modulo `C` and its kernel inside `C`. -/
theorem relativeCodimension_eq_conormalImage_add_saturationDefect
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (A B C : Submodule ℝ V) (hB : B ≤ A ⊓ C) :
    Module.finrank ℝ A - Module.finrank ℝ B =
      (Module.finrank ℝ ↑(A ⊔ C) - Module.finrank ℝ C) +
        (Module.finrank ℝ ↑(A ⊓ C) - Module.finrank ℝ B) := by
  have hCsup : C ≤ A ⊔ C := le_sup_right
  have hBinf : B ≤ A ⊓ C := hB
  have hCdim : Module.finrank ℝ C ≤
      Module.finrank ℝ ↑(A ⊔ C) := Submodule.finrank_mono hCsup
  have hBdim : Module.finrank ℝ B ≤
      Module.finrank ℝ ↑(A ⊓ C) := Submodule.finrank_mono hBinf
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A C
  omega

/-- Sharp coupled conormal/saturation budget.  Unlike the separate
`4 + 1` sufficient bounds, this permits a larger saturation defect whenever
the image in `K_5 / K_2 K_3` is correspondingly smaller. -/
def HasFlat22QuadraticKernelProductConormalSaturationBudgetFive
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  let A := LinearMap.range
    (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))
  let D := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoTwo hflat))
  let C := flat22QuadraticCubicKernelProduct hflat
  (Module.finrank ℝ ↑(A ⊔ C) - Module.finrank ℝ C) +
      (Module.finrank ℝ ↑(A ⊓ C) - Module.finrank ℝ D) ≤ 5

/-- The factor span lies in the middle apolar kernel at a first-order
critical point. -/
theorem admissiblePointCubicSpan_le_middleApolarKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u) :
    Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) ≤
      leftApolarKernel (residualFunctional B p u) 3 3 := by
  rw [Submodule.span_le]
  rintro f ⟨i, rfl⟩
  change admissiblePointCubics u hu i ∈
    leftApolarKernel (residualFunctional B p u) 3 3
  rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
  exact spanU_le_catalecticantKernel hu hfocp
    (Submodule.subset_span ⟨i, rfl⟩)

/-- The invisible product is contained in both the full factor product and
the degree-five kernel square.  This is the structural input which makes the
one-dimensional saturation defect meaningful. -/
theorem quadraticInvisibleProduct_le_full_inf_kernelProduct
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoTwo hflat)) ≤
      LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊓
        flat22QuadraticCubicKernelProduct hflat := by
  let L := Submodule.span ℝ
    (Set.range (admissiblePointCubics u hu))
  let K2 := LinearMap.ker (flatRhoTwo hflat)
  have hL : L ≤ leftApolarKernel (residualFunctional B p u) 3 3 :=
    admissiblePointCubicSpan_le_middleApolarKernel hu hfocp
  apply le_inf
  · have hfull : LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
        submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
      rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
      simp only [Submodule.pi_top, Submodule.map_top]
    rw [hfull]
    exact submoduleProduct_mono le_rfl le_top
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨fg, rfl⟩
    change formMul (fg.1 : Form 3) (fg.2 : Form 2) ∈
      flat22QuadraticCubicKernelProduct hflat
    have hcomm : formMul (fg.1 : Form 3) (fg.2 : Form 2) =
        formMul (fg.2 : Form 2) (fg.1 : Form 3) := by
      apply Subtype.ext
      exact formMul_comm (fg.1 : Form 3) (fg.2 : Form 2)
    rw [hcomm]
    exact formMul_mem_submoduleProduct fg.2.2 (hL fg.1.2)

/-- The coupled conormal/saturation budget is exactly equivalent to the
original product codimension-five inequality. -/
theorem quadraticKernelProduct_budgetFive_iff_productCodimFive
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasFlat22QuadraticKernelProductConormalSaturationBudgetFive
        hflat u hu ↔
      Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) ≤
        Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 5 := by
  let A := LinearMap.range
    (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))
  let D := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoTwo hflat))
  let C := flat22QuadraticCubicKernelProduct hflat
  have hD : D ≤ A ⊓ C :=
    quadraticInvisibleProduct_le_full_inf_kernelProduct
      hu hfocp ell hflat
  have hid :=
    relativeCodimension_eq_conormalImage_add_saturationDefect A D C hD
  change
    (Module.finrank ℝ ↑(A ⊔ C) - Module.finrank ℝ C) +
          (Module.finrank ℝ ↑(A ⊓ C) - Module.finrank ℝ D) ≤ 5 ↔
      Module.finrank ℝ A ≤ Module.finrank ℝ D + 5
  have hDdim : Module.finrank ℝ D ≤ Module.finrank ℝ A :=
    Submodule.finrank_mono (hD.trans inf_le_left)
  rw [← hid]
  omega

/-- Every full factor product remains in the degree-five apolar kernel. -/
theorem quadraticFactorProductRange_le_degreeFiveApolarKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u) :
    LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ≤
      leftApolarKernel (residualFunctional B p u) 5 1 := by
  rintro _ ⟨s, rfl⟩
  rw [indexedFormMulMap_apply]
  apply Submodule.sum_mem
  intro i _hi
  exact formMul_mem_leftApolarKernel
    (admissiblePointCubics u hu i) (s i)
    (admissiblePointCubicSpan_le_middleApolarKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩))

/-- Conormal codimension four plus the single saturation-defect bound imply
the desired product codimension five. -/
theorem quadraticProduct_codim_le_five_of_kernelProduct_conormal_and_saturation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hconormal : Module.finrank ℝ
        (leftApolarKernel (residualFunctional B p u) 5 1) ≤
      Module.finrank ℝ (flat22QuadraticCubicKernelProduct hflat) + 4)
    (hsaturation : Module.finrank ℝ ↑(
        LinearMap.range
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊓
          flat22QuadraticCubicKernelProduct hflat) ≤
      Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) + 1) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 5 := by
  let A := LinearMap.range
    (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))
  let D := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoTwo hflat))
  let C := flat22QuadraticCubicKernelProduct hflat
  let K := leftApolarKernel (residualFunctional B p u) 5 1
  apply finrank_le_add_five_of_conormal_four_of_saturation_one A D C K
  · exact quadraticInvisibleProduct_le_full_inf_kernelProduct
      hu hfocp ell hflat
  · exact quadraticFactorProductRange_le_degreeFiveApolarKernel hu hfocp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨fg, rfl⟩
    exact formMul_mem_leftApolarKernel (fg.1 : Form 2) (fg.2 : Form 3)
      ((flatRhoTwo_eq_zero_iff hflat (fg.1 : Form 2)).1
        (LinearMap.mem_ker.mp fg.1.2))
  · exact hconormal
  · exact hsaturation

/-- Predicate-packaged version of the conormal reduction. -/
theorem quadraticProduct_codim_le_five_of_kernelProduct_conditions
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hconormal :
      HasFlat22QuadraticCubicKernelProductConormalFour hflat)
    (hsaturation :
      HasFlat22QuadraticKernelProductSaturationDefectOne hflat u hu) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 5 :=
  quadraticProduct_codim_le_five_of_kernelProduct_conormal_and_saturation
    hu hfocp ell hflat hconormal hsaturation

end TernarySextic
