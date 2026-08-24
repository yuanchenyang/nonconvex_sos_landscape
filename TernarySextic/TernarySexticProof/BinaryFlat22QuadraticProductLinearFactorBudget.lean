import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowReduction
import TernarySextic.TernarySexticProof.BinaryFlat22SplitCINormalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # The linear-factor block in the rank-two product budget

Write `L` for the factor-cubic span and `K₁` for the one-dimensional
degree-one apolar kernel.  The canonical block

`K₁ (L S₁)`

lies simultaneously in the invisible product `L K₂` and in the fixed
fifteen-dimensional hyperplane block `K₁ S₄`.  Multiplication by a nonzero
generator of `K₁` is injective, so this block has exactly the dimension of
the linear shadow `L S₁`.

Consequently a shadow of dimension at least twelve leaves at most three
saturation directions inside `K₁ S₄`.  Together with the two-dimensional
binary conormal image, this is the desired budget five.  The genuinely hard
colon calculation is therefore confined to shadows ten and eleven.
-/

/-- Degree-five forms divisible by the degree-one apolar kernel. -/
def flat22LinearQuarticBlock (lambda : ApolarFunctional) :
    Submodule ℝ (Form 5) :=
  submoduleProduct (leftApolarKernel lambda 1 5)
    (⊤ : Submodule ℝ (Form 4))

/-- The copy of the factor linear shadow obtained by multiplying with the
degree-one apolar kernel. -/
def flat22FactorLinearShadowBlock
    (lambda : ApolarFunctional) (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Form 5) :=
  submoduleProduct (leftApolarKernel lambda 1 5)
    (submoduleProduct L (⊤ : Submodule ℝ (Form 1)))

private theorem submoduleProduct_span_singleton_eq_restrictedRange_shadow
    {a b : ℕ} (f : Form a) (W : Submodule ℝ (Form b)) :
    submoduleProduct (ℝ ∙ f) W =
      LinearMap.range ((formMulLeft (b := b) f).domRestrict W) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.1.2
    refine ⟨r • x.2, ?_⟩
    change formMul f ((r • x.2 : W) : Form b) =
      formMul (x.1 : Form a) (x.2 : Form b)
    rw [Submodule.coe_smul, formMul_smul_right, ← hr,
      formMul_smul_left]
  · rintro _ ⟨g, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f) g.2

/-- A one-dimensional nonzero factor preserves the dimension of every
homogeneous subspace under multiplication. -/
theorem finrank_submoduleProduct_oneDimensionalFactor
    {a b : ℕ} (E : Submodule ℝ (Form a))
    (W : Submodule ℝ (Form b))
    (hE : Module.finrank ℝ E = 1) :
    Module.finrank ℝ (submoduleProduct E W) =
      Module.finrank ℝ W := by
  have hEne : E ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hE
    omega
  obtain ⟨f, hfE, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
  have hEsp : E = ℝ ∙ f := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem f E).mpr hfE
    · rw [finrank_span_singleton hf, hE]
  rw [hEsp, submoduleProduct_span_singleton_eq_restrictedRange_shadow,
    LinearMap.finrank_range_of_inj]
  intro x y hxy
  apply Subtype.ext
  exact formMulLeft_injective hf hxy

/-- Multiplying a subspace of a binary linear plane by all binary quadrics
adds at most two dimensions beyond multiplication by one fixed nonzero
binary quadric.  This is the field-free two-column shadow count underlying
the conormal image bound. -/
theorem finrank_binaryLinearQuadraticProduct_le_fixedQuadric_add_two
    (W T : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) (hT : T ≤ W)
    (q : Form 2) (hq : q ≠ 0) :
    Module.finrank ℝ
        (submoduleProduct T (binaryQuadrics W)) ≤
      Module.finrank ℝ (submoduleProduct (ℝ ∙ q) T) + 2 := by
  have hTupper : Module.finrank ℝ T ≤ 2 := by
    calc
      Module.finrank ℝ T ≤ Module.finrank ℝ W :=
        Submodule.finrank_mono hT
      _ = 2 := hW
  have hQdim : Module.finrank ℝ
      (submoduleProduct (ℝ ∙ q) T) = Module.finrank ℝ T := by
    apply finrank_submoduleProduct_oneDimensionalFactor
    rw [finrank_span_singleton hq]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ T) with hTzero | hTpos
  · have hTbot : T = ⊥ := Submodule.finrank_eq_zero.mp hTzero
    rw [hTbot]
    rw [submoduleProduct_bot_left, submoduleProduct_bot_right,
      finrank_bot]
    omega
  · have hcases : Module.finrank ℝ T = 1 ∨
        Module.finrank ℝ T = 2 := by omega
    rcases hcases with hTone | hTtwo
    · have hTne : T ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hTone
        omega
      obtain ⟨b, hbT, hb⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hTne
      have hTspan : T = ℝ ∙ b := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
        · exact (Submodule.span_singleton_le_iff_mem b T).mpr hbT
        · rw [finrank_span_singleton hb, hTone]
      have hPdim : Module.finrank ℝ
          (submoduleProduct T (binaryQuadrics W)) = 3 := by
        rw [hTspan,
          submoduleProduct_span_singleton_eq_restrictedRange_shadow,
          LinearMap.finrank_range_of_inj]
        · exact finrank_binaryQuadrics_eq_three_of_finrank_eq_two W hW
        · intro x y hxy
          apply Subtype.ext
          exact formMulLeft_injective hb hxy
      rw [hPdim, hQdim, hTone]
    · have hPle : submoduleProduct T (binaryQuadrics W) ≤
          binaryCubics W := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨tb, rfl⟩
        exact formMul_mem_binaryCubics (hT tb.1.2) tb.2.2
      have hPupper : Module.finrank ℝ
          (submoduleProduct T (binaryQuadrics W)) ≤ 4 := by
        calc
          Module.finrank ℝ (submoduleProduct T (binaryQuadrics W)) ≤
              Module.finrank ℝ (binaryCubics W) :=
            Submodule.finrank_mono hPle
          _ = 4 := finrank_binaryCubics_eq_four_of_finrank_eq_two W hW
      rw [hQdim, hTtwo]
      omega

/-- Adding a subspace `P` to a base costs at most the relative dimension of
`P` over any smaller block `Q` already contained in the base. -/
theorem finrank_sup_le_add_two_of_relative_block
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (Base P Q : Submodule ℝ V)
    (hQP : Q ≤ P) (hQB : Q ≤ Base)
    (hdim : Module.finrank ℝ P ≤ Module.finrank ℝ Q + 2) :
    Module.finrank ℝ ↑(Base ⊔ P) ≤ Module.finrank ℝ Base + 2 := by
  have hQinf : Q ≤ Base ⊓ P := le_inf hQB hQP
  have hinfLower : Module.finrank ℝ Q ≤
      Module.finrank ℝ ↑(Base ⊓ P) := Submodule.finrank_mono hQinf
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Base P
  omega

/-- Grassmann decomposition of a relative codimension with respect to an
arbitrary comparison block.  Unlike the earlier kernel-square version, the
smaller space need not be contained in the comparison block. -/
theorem relativeCodimension_eq_supDiff_add_infDiff_of_le
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (A D E : Submodule ℝ V) (hDA : D ≤ A) :
    Module.finrank ℝ A - Module.finrank ℝ D =
      (Module.finrank ℝ ↑(A ⊔ E) - Module.finrank ℝ ↑(D ⊔ E)) +
        (Module.finrank ℝ ↑(A ⊓ E) - Module.finrank ℝ ↑(D ⊓ E)) := by
  have hDdim : Module.finrank ℝ D ≤ Module.finrank ℝ A :=
    Submodule.finrank_mono hDA
  have hsupLe : D ⊔ E ≤ A ⊔ E := sup_le_sup_right hDA E
  have hsupDim : Module.finrank ℝ ↑(D ⊔ E) ≤
      Module.finrank ℝ ↑(A ⊔ E) := Submodule.finrank_mono hsupLe
  have hinfLe : D ⊓ E ≤ A ⊓ E := inf_le_inf_right E hDA
  have hinfDim : Module.finrank ℝ ↑(D ⊓ E) ≤
      Module.finrank ℝ ↑(A ⊓ E) := Submodule.finrank_mono hinfLe
  have hA := Submodule.finrank_sup_add_finrank_inf_eq A E
  have hD := Submodule.finrank_sup_add_finrank_inf_eq D E
  omega

/-- The fixed linear-factor block has dimension fifteen in essential rank
two. -/
theorem finrank_flat22LinearQuarticBlock_eq_fifteen
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (flat22LinearQuarticBlock lambda) = 15 := by
  rw [flat22LinearQuarticBlock,
    finrank_submoduleProduct_oneDimensionalFactor
      (leftApolarKernel lambda 1 5)
      (⊤ : Submodule ℝ (Form 4))
      (finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1),
    finrank_top, finrank_form_four]

/-- The shadow block lies in the fixed linear-factor block. -/
theorem flat22FactorLinearShadowBlock_le_linearQuarticBlock
    (lambda : ApolarFunctional) (L : Submodule ℝ (Form 3)) :
    flat22FactorLinearShadowBlock lambda L ≤
      flat22LinearQuarticBlock lambda := by
  exact submoduleProduct_mono le_rfl le_top

/-- At a flat first-order critical point, the shadow block also lies in the
invisible quadratic product. -/
theorem flat22FactorLinearShadowBlock_le_invisibleProduct
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    flat22FactorLinearShadowBlock (residualFunctional B p u)
        (rankFiveFactorCubicSpan u hu) ≤
      submoduleProduct (rankFiveFactorCubicSpan u hu)
        (LinearMap.ker (flatRhoTwo hflat)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨kp, rfl⟩
  refine Submodule.span_induction
    (p := fun (g : Form 4) _hg ↦
      formMul (kp.1 : Form 1) g ∈
        submoduleProduct (rankFiveFactorCubicSpan u hu)
          (LinearMap.ker (flatRhoTwo hflat)))
    ?_ ?_ ?_ ?_ kp.2.2
  · rintro _ ⟨fl, rfl⟩
    have hcoef : formMul (kp.1 : Form 1) (fl.2 : Form 1) ∈
        LinearMap.ker (flatRhoTwo hflat) := by
      rw [LinearMap.mem_ker]
      exact (flatRhoTwo_eq_zero_iff hflat _).2
        (formMul_mem_leftApolarKernel
          (kp.1 : Form 1) (fl.2 : Form 1) kp.1.2)
    have hassoc :
        formMul (kp.1 : Form 1)
            (formMul (fl.1 : Form 3) (fl.2 : Form 1)) =
          formMul (fl.1 : Form 3)
            (formMul (kp.1 : Form 1) (fl.2 : Form 1)) := by
      apply Subtype.ext
      simp only [formMul]
      ring
    rw [hassoc]
    exact formMul_mem_submoduleProduct fl.1.2 hcoef
  · change formMul (kp.1 : Form 1) (0 : Form 4) ∈
      submoduleProduct (rankFiveFactorCubicSpan u hu)
        (LinearMap.ker (flatRhoTwo hflat))
    rw [formMul_zero_right]
    exact Submodule.zero_mem _
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_right]
    exact Submodule.add_mem _ hfmem hgmem
  · intro r f _hf hfmem
    rw [formMul_smul_right]
    exact Submodule.smul_mem _ r hfmem

/-- The shadow block has exactly the linear-shadow dimension. -/
theorem finrank_flat22FactorLinearShadowBlock
    (lambda : ApolarFunctional) (L : Submodule ℝ (Form 3))
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    Module.finrank ℝ (flat22FactorLinearShadowBlock lambda L) =
      Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) := by
  exact finrank_submoduleProduct_oneDimensionalFactor
    (leftApolarKernel lambda 1 5)
    (submoduleProduct L (⊤ : Submodule ℝ (Form 1)))
    (finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1)

/-- A twelve-dimensional factor shadow leaves at most three directions in
the intersection with the fixed linear-factor block beyond the invisible
product. -/
theorem flat22_linearFactor_saturationDefect_le_three_of_twelve_le_shadow
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (hshadow : 12 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1)))) :
    Module.finrank ℝ ↑(
        LinearMap.range
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊓
          flat22LinearQuarticBlock (residualFunctional B p u)) ≤
      Module.finrank ℝ ↑(
        submoduleProduct (rankFiveFactorCubicSpan u hu)
            (LinearMap.ker (flatRhoTwo hflat)) ⊓
          flat22LinearQuarticBlock (residualFunctional B p u)) + 3 := by
  let lambda := residualFunctional B p u
  let L := rankFiveFactorCubicSpan u hu
  let A := LinearMap.range
    (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))
  let D := submoduleProduct L (LinearMap.ker (flatRhoTwo hflat))
  let E := flat22LinearQuarticBlock lambda
  let S := flat22FactorLinearShadowBlock lambda L
  have hSE : S ≤ E :=
    flat22FactorLinearShadowBlock_le_linearQuarticBlock lambda L
  have hSD : S ≤ D := by
    exact flat22FactorLinearShadowBlock_le_invisibleProduct hu ell hflat
  have hSinf : S ≤ D ⊓ E := le_inf hSD hSE
  have hSdim : 12 ≤ Module.finrank ℝ S := by
    rw [finrank_flat22FactorLinearShadowBlock lambda L h1]
    exact hshadow
  have hinfLower : 12 ≤ Module.finrank ℝ ↑(D ⊓ E) :=
    hSdim.trans (Submodule.finrank_mono hSinf)
  have hAE : A ⊓ E ≤ E := inf_le_right
  have hAEupper : Module.finrank ℝ ↑(A ⊓ E) ≤ 15 := by
    calc
      Module.finrank ℝ ↑(A ⊓ E) ≤ Module.finrank ℝ E :=
        Submodule.finrank_mono hAE
      _ = 15 := finrank_flat22LinearQuarticBlock_eq_fifteen lambda h1
  change Module.finrank ℝ ↑(A ⊓ E) ≤
    Module.finrank ℝ ↑(D ⊓ E) + 3
  omega

/-- Modulo the fixed linear-factor block, allowing every quadratic
coefficient adds at most two directions beyond coefficients in the flat
quadratic kernel.  This is the unconditional binary half of the coupled
rank-two budget. -/
theorem flat22_linearFactor_conormalImage_le_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2) :
    Module.finrank ℝ ↑(
        LinearMap.range
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊔
          flat22LinearQuarticBlock (residualFunctional B p u)) ≤
      Module.finrank ℝ ↑(
        submoduleProduct (rankFiveFactorCubicSpan u hu)
            (LinearMap.ker (flatRhoTwo hflat)) ⊔
          flat22LinearQuarticBlock (residualFunctional B p u)) + 2 := by
  let lambda := residualFunctional B p u
  have h3 : apolarHilbertValue lambda 3 3 = 2 :=
    apolarHilbertValue_three_eq_two_of_flat22 hflat h2
  obtain ⟨e, q, a, b, he, hq, hK1, hQ2, hdecomp⟩ :=
    exists_binaryFlat22_factorCofactors hu hfocp h1 h2 h3
  let bForm : Fin 5 → Form 1 := fun i ↦ (b i : Form 1)
  let L := rankFiveFactorCubicSpan u hu
  let T : Submodule ℝ (Form 1) :=
    Submodule.span ℝ (Set.range bForm)
  let P : Submodule ℝ (Form 3) :=
    submoduleProduct T (essentialQuadrics lambda)
  let Q : Submodule ℝ (Form 3) :=
    submoduleProduct (ℝ ∙ q) T
  let RP : Submodule ℝ (Form 5) :=
    submoduleProduct (ℝ ∙ q) P
  let RQ : Submodule ℝ (Form 5) :=
    submoduleProduct (ℝ ∙ q) Q
  let D : Submodule ℝ (Form 5) :=
    submoduleProduct L (LinearMap.ker (flatRhoTwo hflat))
  let E : Submodule ℝ (Form 5) := flat22LinearQuarticBlock lambda
  let Base : Submodule ℝ (Form 5) := D ⊔ E
  have hWdim : Module.finrank ℝ (essentialLinearSpace lambda) = 2 := by
    simpa [lambda] using (finrank_essentialLinearSpace lambda).trans h1
  have hTle : T ≤ essentialLinearSpace lambda := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (b i).2
  have hqEssential : q ∈ essentialQuadrics lambda := by
    have hqBinary : q ∈ binaryQuadraticApolarKernel lambda := by
      rw [hQ2]
      exact Submodule.mem_span_singleton_self q
    exact hqBinary.1
  have hqK2 : q ∈ LinearMap.ker (flatRhoTwo hflat) := by
    rw [LinearMap.mem_ker]
    apply (flatRhoTwo_eq_zero_iff hflat q).2
    have hqBinary : q ∈ binaryQuadraticApolarKernel lambda := by
      rw [hQ2]
      exact Submodule.mem_span_singleton_self q
    exact hqBinary.2
  have heK1 : e ∈ leftApolarKernel lambda 1 5 := by
    rw [hK1]
    exact Submodule.mem_span_singleton_self e
  have hQleP : Q ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨qt, rfl⟩
    have hqtEssential : (qt.1 : Form 2) ∈ essentialQuadrics lambda := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp qt.1.2
      rw [← hc]
      exact (essentialQuadrics lambda).smul_mem c hqEssential
    have hmem := formMul_mem_submoduleProduct qt.2.2 hqtEssential
    have hcomm : formMul (qt.1 : Form 2) (qt.2 : Form 1) =
        formMul (qt.2 : Form 1) (qt.1 : Form 2) := by
      apply Subtype.ext
      exact formMul_comm (qt.1 : Form 2) (qt.2 : Form 1)
    change formMul (qt.1 : Form 2) (qt.2 : Form 1) ∈ P
    rw [hcomm]
    exact hmem
  have hRQleRP : RQ ≤ RP :=
    submoduleProduct_mono le_rfl hQleP
  have hPQdim : Module.finrank ℝ P ≤ Module.finrank ℝ Q + 2 := by
    exact finrank_binaryLinearQuadraticProduct_le_fixedQuadric_add_two
      (essentialLinearSpace lambda) T hWdim hTle q hq
  have hRPQdim : Module.finrank ℝ RP ≤ Module.finrank ℝ RQ + 2 := by
    have hspan : Module.finrank ℝ (ℝ ∙ q) = 1 :=
      finrank_span_singleton hq
    calc
      Module.finrank ℝ RP = Module.finrank ℝ P := by
        exact finrank_submoduleProduct_oneDimensionalFactor
          (ℝ ∙ q) P hspan
      _ ≤ Module.finrank ℝ Q + 2 := hPQdim
      _ = Module.finrank ℝ RQ + 2 := by
        rw [finrank_submoduleProduct_oneDimensionalFactor
          (ℝ ∙ q) Q hspan]
  have hqSqTBase : ∀ beta : Form 1, beta ∈ T →
      formMul q (formMul q beta) ∈ Base := by
    intro beta hbeta
    refine Submodule.span_induction
      (p := fun (z : Form 1) _hz ↦
        formMul q (formMul q z) ∈ Base)
      ?_ ?_ ?_ ?_ hbeta
    · rintro _ ⟨i, rfl⟩
      have hfiL : admissiblePointCubics u hu i ∈ L :=
        Submodule.subset_span (Set.mem_range_self i)
      have hfiqD : formMul (admissiblePointCubics u hu i) q ∈ D :=
        formMul_mem_submoduleProduct hfiL hqK2
      have heQuarticE : formMul e (formMul (a i) q) ∈ E :=
        formMul_mem_submoduleProduct heK1 Submodule.mem_top
      have hidentity : formMul q (formMul q (bForm i)) =
          formMul (admissiblePointCubics u hu i) q -
            formMul e (formMul (a i) q) := by
        have hdecomp' : admissiblePointCubics u hu i =
            formMul e (a i) + formMul q (b i : Form 1) := hdecomp i
        rw [hdecomp']
        apply Subtype.ext
        simp [bForm, formMul]
        ring
      rw [hidentity]
      exact Base.sub_mem (Submodule.mem_sup_left hfiqD)
        (Submodule.mem_sup_right heQuarticE)
    · change formMul q (formMul q (0 : Form 1)) ∈ Base
      simp
    · intro x y _hx _hy hxmem hymem
      rw [formMul_add_right, formMul_add_right]
      exact Base.add_mem hxmem hymem
    · intro r x _hx hxmem
      rw [formMul_smul_right, formMul_smul_right]
      exact Base.smul_mem r hxmem
  have hRQBase : RQ ≤ Base := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨qr, rfl⟩
    refine Submodule.span_induction
      (p := fun (z : Form 3) _hz ↦ formMul (qr.1 : Form 2) z ∈ Base)
      ?_ ?_ ?_ ?_ qr.2.2
    · rintro _ ⟨qt, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp qr.1.2
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp qt.1.2
      have hbase := hqSqTBase (qt.2 : Form 1) qt.2.2
      have heq : formMul (qr.1 : Form 2)
          (formMul (qt.1 : Form 2) (qt.2 : Form 1)) =
          (c * d) • formMul q (formMul q (qt.2 : Form 1)) := by
        rw [← hc, ← hd, formMul_smul_left, formMul_smul_left,
          formMul_smul_right]
        exact (mul_smul c d _).symm
      rw [heq]
      exact Base.smul_mem (c * d) hbase
    · change formMul (qr.1 : Form 2) (0 : Form 3) ∈ Base
      simp
    · intro x y _hx _hy hxmem hymem
      rw [formMul_add_right]
      exact Base.add_mem hxmem hymem
    · intro r x _hx hxmem
      rw [formMul_smul_right]
      exact Base.smul_mem r hxmem
  have hBaseRP : Module.finrank ℝ ↑(Base ⊔ RP) ≤
      Module.finrank ℝ Base + 2 :=
    finrank_sup_le_add_two_of_relative_block Base RP RQ
      hRQleRP hRQBase hRPQdim
  have hfull : LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [L, rankFiveFactorCubicSpan]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hAin : submoduleProduct L (⊤ : Submodule ℝ (Form 2)) ≤
      Base ⊔ RP := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨fs, rfl⟩
    refine Submodule.span_induction
      (p := fun (f : Form 3) _hf ↦
        formMul f (fs.2 : Form 2) ∈ Base ⊔ RP)
      ?_ ?_ ?_ ?_ fs.1.2
    · rintro _ ⟨i, rfl⟩
      have hsTop : (fs.2 : Form 2) ∈
          leftApolarKernel lambda 2 4 ⊔ essentialQuadrics lambda := by
        rw [apolarKernel_sup_essentialQuadrics]
        trivial
      obtain ⟨k, hk, g, hg, hsum⟩ := Submodule.mem_sup.mp hsTop
      have hkFlat : k ∈ LinearMap.ker (flatRhoTwo hflat) := by
        rw [LinearMap.mem_ker]
        exact (flatRhoTwo_eq_zero_iff hflat k).2 hk
      have hfiL : admissiblePointCubics u hu i ∈ L :=
        Submodule.subset_span (Set.mem_range_self i)
      have hker : formMul (admissiblePointCubics u hu i) k ∈ D :=
        formMul_mem_submoduleProduct hfiL hkFlat
      have hepart : formMul e (formMul (a i) g) ∈ E :=
        formMul_mem_submoduleProduct heK1 Submodule.mem_top
      have hbgP : formMul (bForm i) g ∈ P :=
        formMul_mem_submoduleProduct
          (Submodule.subset_span (Set.mem_range_self i)) hg
      have hqpart : formMul q (formMul (bForm i) g) ∈ RP :=
        formMul_mem_submoduleProduct
          (Submodule.mem_span_singleton_self q) hbgP
      have hessential : formMul (admissiblePointCubics u hu i) g =
          formMul e (formMul (a i) g) +
            formMul q (formMul (bForm i) g) := by
        have hdecomp' : admissiblePointCubics u hu i =
            formMul e (a i) + formMul q (b i : Form 1) := hdecomp i
        rw [hdecomp', formMul_add_left]
        apply Subtype.ext
        simp only [bForm, formMul]
        ring_nf
      have hsplit : formMul (admissiblePointCubics u hu i)
          (fs.2 : Form 2) =
          formMul (admissiblePointCubics u hu i) k +
            formMul (admissiblePointCubics u hu i) g := by
        rw [← hsum, formMul_add_right]
      rw [hsplit, hessential]
      exact (Base ⊔ RP).add_mem
        (Submodule.mem_sup_left (Submodule.mem_sup_left hker))
        ((Base ⊔ RP).add_mem
          (Submodule.mem_sup_left (Submodule.mem_sup_right hepart))
          (Submodule.mem_sup_right hqpart))
    · change formMul (0 : Form 3) (fs.2 : Form 2) ∈ Base ⊔ RP
      rw [formMul_zero_left]
      exact Submodule.zero_mem _
    · intro f g _hf _hg hfmem hgmem
      rw [formMul_add_left]
      exact (Base ⊔ RP).add_mem hfmem hgmem
    · intro r f _hf hfmem
      rw [formMul_smul_left]
      exact (Base ⊔ RP).smul_mem r hfmem
  have hsupLe :
      LinearMap.range
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊔ E ≤
        Base ⊔ RP := by
    apply sup_le
    · rw [hfull]
      exact hAin
    · exact le_sup_of_le_left le_sup_right
  calc
    Module.finrank ℝ ↑(
        LinearMap.range
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ⊔ E) ≤
        Module.finrank ℝ ↑(Base ⊔ RP) := Submodule.finrank_mono hsupLe
    _ ≤ Module.finrank ℝ Base + 2 := hBaseRP

/-- The rank-two product codimension-five estimate is unconditional on the
large-shadow branch.  Hence all remaining normalized/colon analysis is
confined to linear shadows of dimensions ten and eleven. -/
theorem quadraticProduct_codim_le_five_of_twelve_le_linearShadow
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hshadow : 12 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1)))) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (LinearMap.ker (flatRhoTwo hflat))) + 5 := by
  let lambda := residualFunctional B p u
  let A := LinearMap.range
    (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))
  let D := submoduleProduct (rankFiveFactorCubicSpan u hu)
    (LinearMap.ker (flatRhoTwo hflat))
  let E := flat22LinearQuarticBlock lambda
  have hfull : A = submoduleProduct (rankFiveFactorCubicSpan u hu)
      (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [A]
    unfold rankFiveFactorCubicSpan
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hDA : D ≤ A := by
    rw [hfull]
    exact submoduleProduct_mono le_rfl le_top
  have himage : Module.finrank ℝ ↑(A ⊔ E) ≤
      Module.finrank ℝ ↑(D ⊔ E) + 2 := by
    exact flat22_linearFactor_conormalImage_le_two
      hu hfocp ell hflat h1 h2
  have hsaturation : Module.finrank ℝ ↑(A ⊓ E) ≤
      Module.finrank ℝ ↑(D ⊓ E) + 3 := by
    exact flat22_linearFactor_saturationDefect_le_three_of_twelve_le_shadow
      hu ell hflat h1 hshadow
  have hid := relativeCodimension_eq_supDiff_add_infDiff_of_le A D E hDA
  have hDdim : Module.finrank ℝ D ≤ Module.finrank ℝ A :=
    Submodule.finrank_mono hDA
  change Module.finrank ℝ A ≤ Module.finrank ℝ D + 5
  omega

end TernarySextic
