import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductCodimensionFive
import TernarySextic.TernarySexticProof.BinaryFlat22SplitVisibleProduct
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowProduct

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

namespace TernarySextic

/-! # The fixed `(1,2)` complete-intersection conormal bound

For a flat binary Hilbert pair `(2,2)`, write the quadratic apolar kernel as
`(e,q)`, with `e` transverse to the essential binary plane `W`.  The linear
shadow of the eight-dimensional cubic kernel is the whole thirteen-
dimensional quartic kernel.  Hence its product with the quadratic kernel
contains the thirteen-dimensional block `e K₄`.  It also contains the two
directions `q² W`, which are disjoint from all multiples of `e`.  This gives
the required fifteen-dimensional kernel square, equivalently conormal
codimension four in the nineteen-dimensional quintic apolar kernel. -/

private theorem homogenizeForm_ne_zero_conormal
    {d : ℕ} {f : Form d} (hf : f ≠ 0) :
    homogenizeForm f ≠ 0 := by
  intro hzero
  exact hf (homogenizeForm_injective d (by simpa using hzero))

private theorem homogenizedLinear_prime_conormal
    {e : Form 1} (he : e ≠ 0) : Prime (homogenizeForm e) := by
  rw [← irreducible_iff_prime]
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (homogenizeForm_isHomogeneous e).totalDegree
      (homogenizeForm_ne_zero_conormal he)
  · intro x hx
    obtain ⟨i, hi⟩ := MvPolynomial.exists_coeff_ne_zero
      (homogenizeForm_ne_zero_conormal he)
    obtain ⟨y, hy⟩ := hx i
    have hxne : x ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hy
      exact hi hy
    exact isUnit_iff_ne_zero.mpr hxne

private def linearQuadraticMultiples (e : Form 1) :
    Submodule ℝ (Form 2) :=
  LinearMap.range (formMulLeft (b := 1) e)

private theorem linearQuadraticMultiples_eq_product
    (e : Form 1) :
    linearQuadraticMultiples e =
      submoduleProduct (ℝ ∙ e) (⊤ : Submodule ℝ (Form 1)) := by
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self e) Submodule.mem_top
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.1.2
    refine ⟨c • x.2, ?_⟩
    change formMul e (c • (x.2 : Form 1)) =
      formMul (x.1 : Form 1) (x.2 : Form 1)
    rw [formMul_smul_right, ← hc, formMul_smul_left]

private theorem product_le_linearQuadraticMultiples_left
    (e : Form 1) (X : Submodule ℝ (Form 1)) :
    submoduleProduct (ℝ ∙ e) X ≤ linearQuadraticMultiples e := by
  rw [linearQuadraticMultiples_eq_product]
  exact submoduleProduct_mono le_rfl le_top

private theorem product_le_linearQuadraticMultiples_right
    (e : Form 1) (X : Submodule ℝ (Form 1)) :
    submoduleProduct X (ℝ ∙ e) ≤ linearQuadraticMultiples e := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2.2
  refine ⟨c • x.1, ?_⟩
  change formMul e (c • (x.1 : Form 1)) =
    formMul (x.1 : Form 1) (x.2 : Form 1)
  apply Subtype.ext
  rw [← hc]
  simp [formMul, MvPolynomial.smul_eq_C_mul]
  ring

private theorem disjoint_linearQuadraticMultiples_binaryQuadrics
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (e : Form 1) (he : e ≠ 0)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e) :
    Disjoint (linearQuadraticMultiples e)
      (essentialQuadrics lambda) := by
  let W := essentialLinearSpace lambda
  let A := linearQuadraticMultiples e
  let G := essentialQuadrics lambda
  have hEW : (ℝ ∙ e) ⊔ W = ⊤ := by
    rw [← hK1]
    exact apolarKernel_sup_essentialLinearSpace lambda
  have hsup : A ⊔ G = ⊤ := by
    apply top_unique
    rw [← submoduleProduct_top_linears_eq_top, ← hEW]
    simp only [submoduleProduct_sup_left, submoduleProduct_sup_right]
    apply sup_le
    · apply sup_le
      · exact (product_le_linearQuadraticMultiples_left e (ℝ ∙ e)).trans
          (show A ≤ A ⊔ G from le_sup_left)
      · exact (product_le_linearQuadraticMultiples_right e W).trans
          (show A ≤ A ⊔ G from le_sup_left)
    · apply sup_le
      · exact (product_le_linearQuadraticMultiples_left e W).trans
          (show A ≤ A ⊔ G from le_sup_left)
      · exact le_sup_right
  have hAdim : Module.finrank ℝ A = 3 := by
    change Module.finrank ℝ (LinearMap.range (formMulLeft (b := 1) e)) = 3
    rw [LinearMap.finrank_range_of_inj (formMulLeft_injective he),
      finrank_form_one]
  have hWdim : Module.finrank ℝ W = 2 := by
    simpa [W] using (finrank_essentialLinearSpace lambda).trans h1
  have hGdim : Module.finrank ℝ G = 3 := by
    simpa [G, essentialQuadrics] using
      finrank_binaryQuadrics_eq_three_of_finrank_eq_two W hWdim
  rw [disjoint_iff_inf_le]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A G
  rw [hsup, finrank_top, finrank_form_two, hAdim, hGdim] at hdim
  have hbot : Module.finrank ℝ ↑(A ⊓ G) = 0 := by omega
  exact (Submodule.finrank_eq_zero.mp hbot).le

private theorem homogenized_e_not_dvd_q_flat22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e)
    (hQ2 : binaryQuadraticApolarKernel lambda = ℝ ∙ q) :
    ¬ homogenizeForm e ∣ homogenizeForm q := by
  intro hdiv
  obtain ⟨l, hql⟩ := exists_linearFactor_of_homogenize_dvd e he q hdiv
  have hqA : q ∈ linearQuadraticMultiples e := by
    exact ⟨l, hql.symm⟩
  have hqQ : q ∈ binaryQuadraticApolarKernel lambda := by
    rw [hQ2]
    exact Submodule.mem_span_singleton_self q
  have hqG : q ∈ essentialQuadrics lambda := hqQ.1
  have hzero := Submodule.disjoint_def.mp
    (disjoint_linearQuadraticMultiples_binaryQuadrics lambda h1 e he hK1)
      q hqA hqG
  exact hq hzero

/-- The two generators in the binary flat `(1,2)` complete-intersection
presentation are relatively prime after honest homogenization. -/
theorem homogenized_e_q_isRelPrime_flat22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e)
    (hQ2 : binaryQuadraticApolarKernel lambda = ℝ ∙ q) :
    IsRelPrime (homogenizeForm e) (homogenizeForm q) := by
  apply (irreducible_iff_prime.mpr
    (homogenizedLinear_prime_conormal he)).isRelPrime_iff_not_dvd.mpr
  exact homogenized_e_not_dvd_q_flat22 lambda h1 e q he hq hK1 hQ2

private theorem disjoint_eQuartics_qSqEssentialLinears
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e)
    (hQ2 : binaryQuadraticApolarKernel lambda = ℝ ∙ q) :
    Disjoint
      (LinearMap.range (formMulLeft (b := 4) e))
      (LinearMap.range
        ((formMulLeft (b := 1) (formMul q q)).domRestrict
          (essentialLinearSpace lambda))) := by
  rw [Submodule.disjoint_def]
  intro z hzE hzQ
  obtain ⟨f, hf⟩ := hzE
  obtain ⟨w, hw⟩ := hzQ
  by_cases hwzero : (w : Form 1) = 0
  · have ww : w = 0 := Subtype.ext hwzero
    subst w
    simpa using hw.symm
  change formMul e f = z at hf
  change formMul (formMul q q) (w : Form 1) = z at hw
  have hhom := congrArg (@homogenizeForm 5) (hf.trans hw.symm)
  simp only [homogenizeForm_formMul] at hhom
  let E := homogenizeForm e
  let Q := homogenizeForm q
  let R := homogenizeForm (w : Form 1)
  have hdiv : E ∣ Q ^ 2 * R := by
    refine ⟨homogenizeForm f, ?_⟩
    simpa [E, Q, R, pow_two, mul_assoc] using hhom.symm
  have hprime : Prime E := by
    simpa [E] using homogenizedLinear_prime_conormal he
  rcases hprime.dvd_mul.mp hdiv with hQpow | hR
  · have hQ : E ∣ Q := hprime.dvd_of_dvd_pow hQpow
    exact False.elim ((homogenized_e_not_dvd_q_flat22
      lambda h1 e q he hq hK1 hQ2) (by simpa [E, Q] using hQ))
  · have heWLI : LinearIndependent ℝ ![e, (w : Form 1)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have hae : a • e ∈ leftApolarKernel lambda 1 5 := by
        rw [hK1]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e)
      have haw : a • e ∈ essentialLinearSpace lambda := by
        have haeq : a • e = -(b • (w : Form 1)) :=
          eq_neg_of_add_eq_zero_left hab
        rw [haeq]
        exact (essentialLinearSpace lambda).neg_mem
          ((essentialLinearSpace lambda).smul_mem b w.2)
      have hazero : a • e = 0 :=
        Submodule.disjoint_def.mp
          (essentialLinearSpace_isCompl lambda).disjoint
            (a • e) hae haw
      have ha : a = 0 := by simpa [he] using hazero
      have hbzero : b • (w : Form 1) = 0 := by simpa [ha] using hab
      have hb : b = 0 := by simpa [hwzero] using hbzero
      exact ⟨ha, hb⟩
    have hrel : IsRelPrime E R := by
      simpa [E, R] using homogenizedLinearPair_isRelPrime heWLI
    have hunit : IsUnit E := hrel.isUnit_of_dvd hR
    exact False.elim (hprime.not_unit hunit)

/-- The fixed complete-intersection square has codimension at most four in
the degree-five apolar kernel in Hilbert pair `(2,2)`. -/
theorem flat22_quadraticCubicKernelProduct_conormal_codim_le_four
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    Module.finrank ℝ (leftApolarKernel lambda 5 1) ≤
      Module.finrank ℝ (flat22QuadraticCubicKernelProduct hflat) + 4 := by
  have h3 : apolarHilbertValue lambda 3 3 = 2 := by
    have hdim := (LinearEquiv.ofBijective
      (flatLefschetzMap lambda ell) hflat).finrank_eq
    rw [finrank_apolarPieceTwo_eq_hilbert,
      finrank_apolarPieceThree_eq_hilbert, h2] at hdim
    exact hdim.symm
  have h4 : apolarHilbertValue lambda 4 2 = 2 := by
    rw [apolarHilbertValue_comm]
    exact h2
  have h5 : apolarHilbertValue lambda 5 1 = 2 := by
    rw [apolarHilbertValue_comm]
    exact h1
  let K2 := leftApolarKernel lambda 2 4
  let K3 := leftApolarKernel lambda 3 3
  let K4 := leftApolarKernel lambda 4 2
  let K5 := leftApolarKernel lambda 5 1
  have hK2eq : LinearMap.ker (flatRhoTwo hflat) = K2 := by
    ext f
    rw [LinearMap.mem_ker]
    exact flatRhoTwo_eq_zero_iff hflat f
  have hK3dim : Module.finrank ℝ K3 = 8 := by
    have hdim := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 3 3 + Module.finrank ℝ K3 =
      Module.finrank ℝ (Form 3) at hdim
    rw [h3, finrank_form_three] at hdim
    omega
  have hK4dim : Module.finrank ℝ K4 = 13 := by
    have hdim := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 4 2 + Module.finrank ℝ K4 =
      Module.finrank ℝ (Form 4) at hdim
    rw [h4, finrank_form_four] at hdim
    omega
  have hK5dim : Module.finrank ℝ K5 = 19 := by
    have hdim := (apolarPairingAt lambda 5 1).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 5 1 + Module.finrank ℝ K5 =
      Module.finrank ℝ (Form 5) at hdim
    rw [h5, finrank_form_five] at hdim
    omega
  let P := submoduleProduct K3 (⊤ : Submodule ℝ (Form 1))
  have hPle : P ≤ K4 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact formMul_mem_leftApolarKernel
      (x.1 : Form 3) (x.2 : Form 1) x.1.2
  have hPdimLower : 13 ≤ Module.finrank ℝ P := by
    exact finrank_submoduleProduct_cubic_linears_ge_thirteen_of_finrank_eight
      K3 hK3dim
  have hPdimUpper : Module.finrank ℝ P ≤ 13 := by
    rw [← hK4dim]
    exact Submodule.finrank_mono hPle
  have hPdim : Module.finrank ℝ P = 13 := by omega
  have hPeq : P = K4 :=
    Submodule.eq_of_le_of_finrank_eq hPle (by rw [hPdim, hK4dim])
  obtain ⟨e, q, he, hq, hK1, hQ2, _hdecomp⟩ :=
    exists_binaryFlat22_completeIntersection_decomposition
      lambda h1 h2 h3
  let W := essentialLinearSpace lambda
  let Eblock : Submodule ℝ (Form 5) :=
    LinearMap.range ((formMulLeft (b := 4) e).domRestrict K4)
  let Qblock : Submodule ℝ (Form 5) :=
    LinearMap.range
      ((formMulLeft (b := 1) (formMul q q)).domRestrict W)
  let C := flat22QuadraticCubicKernelProduct hflat
  have heK1 : e ∈ leftApolarKernel lambda 1 5 := by
    rw [hK1]
    exact Submodule.mem_span_singleton_self e
  have hqK2 : q ∈ K2 := by
    have hqBinary : q ∈ binaryQuadraticApolarKernel lambda := by
      rw [hQ2]
      exact Submodule.mem_span_singleton_self q
    exact hqBinary.2
  have hEP : ∀ g : Form 4, g ∈ P → formMul e g ∈ C := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨x, rfl⟩ := hg
        have helK2 : formMul e (x.2 : Form 1) ∈
            LinearMap.ker (flatRhoTwo hflat) := by
          rw [hK2eq]
          exact formMul_mem_leftApolarKernel e (x.2 : Form 1) heK1
        change formMul e (formMul (x.1 : Form 3) (x.2 : Form 1)) ∈ C
        have htarget := formMul_mem_submoduleProduct helK2 x.1.2
        change formMul (formMul e (x.2 : Form 1)) (x.1 : Form 3) ∈ C at htarget
        have heq : formMul e (formMul (x.1 : Form 3) (x.2 : Form 1)) =
            formMul (formMul e (x.2 : Form 1)) (x.1 : Form 3) := by
          apply Subtype.ext
          simp [formMul]
          ring
        rwa [heq]
    | zero => simp
    | add f g _hf _hg hfmem hgmem =>
        simpa [formMul_add_right] using C.add_mem hfmem hgmem
    | smul c f _hf hfmem =>
        simpa [formMul_smul_right] using C.smul_mem c hfmem
  have hEle : Eblock ≤ C := by
    rintro _ ⟨f, rfl⟩
    have hfP : (f : Form 4) ∈ P := by
      rw [hPeq]
      exact f.2
    exact hEP (f : Form 4) hfP
  have hQle : Qblock ≤ C := by
    rintro _ ⟨w, rfl⟩
    have hqKer : q ∈ LinearMap.ker (flatRhoTwo hflat) := by
      rw [hK2eq]
      exact hqK2
    have hqwK3 : formMul q (w : Form 1) ∈ K3 :=
      formMul_mem_leftApolarKernel q (w : Form 1) hqK2
    have hmem := formMul_mem_submoduleProduct hqKer hqwK3
    change formMul q (formMul q (w : Form 1)) ∈ C at hmem
    change formMul (formMul q q) (w : Form 1) ∈ C
    have heq : formMul (formMul q q) (w : Form 1) =
        formMul q (formMul q (w : Form 1)) := by
      apply Subtype.ext
      simp [formMul]
      ring
    rwa [heq]
  have hEdim : Module.finrank ℝ Eblock = 13 := by
    have hinj : Function.Injective
        ((formMulLeft (b := 4) e).domRestrict K4) := by
      intro x y hxy
      apply Subtype.ext
      exact formMulLeft_injective he hxy
    rw [show Eblock = LinearMap.range
        ((formMulLeft (b := 4) e).domRestrict K4) from rfl,
      LinearMap.finrank_range_of_inj hinj, hK4dim]
  have hWdim : Module.finrank ℝ W = 2 := by
    simpa [W] using (finrank_essentialLinearSpace lambda).trans h1
  have hqq : formMul q q ≠ 0 := by
    intro hzero
    have hval := congrArg Subtype.val hzero
    simp only [formMul, Submodule.coe_zero] at hval
    exact (mul_ne_zero (fun hz ↦ hq (Subtype.ext hz))
      (fun hz ↦ hq (Subtype.ext hz))) hval
  have hQdim : Module.finrank ℝ Qblock = 2 := by
    have hinj : Function.Injective
        ((formMulLeft (b := 1) (formMul q q)).domRestrict W) := by
      intro x y hxy
      apply Subtype.ext
      exact formMulLeft_injective hqq hxy
    rw [show Qblock = LinearMap.range
        ((formMulLeft (b := 1) (formMul q q)).domRestrict W) from rfl,
      LinearMap.finrank_range_of_inj hinj, hWdim]
  have hEblockLeFull : Eblock ≤
      LinearMap.range (formMulLeft (b := 4) e) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨(f : Form 4), rfl⟩
  have hdisjFull := disjoint_eQuartics_qSqEssentialLinears
    lambda h1 e q he hq hK1 hQ2
  have hdisj : Disjoint Eblock Qblock :=
    hdisjFull.mono hEblockLeFull le_rfl
  have hsumLower : 15 ≤ Module.finrank ℝ ↑(Eblock ⊔ Qblock) := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Eblock Qblock
    rw [hdisj.eq_bot, finrank_bot, add_zero, hEdim, hQdim] at hdim
    omega
  have hsumLe : Eblock ⊔ Qblock ≤ C := sup_le hEle hQle
  have hCdim : 15 ≤ Module.finrank ℝ C :=
    hsumLower.trans (Submodule.finrank_mono hsumLe)
  change Module.finrank ℝ K5 ≤ Module.finrank ℝ C + 4
  rw [hK5dim]
  omega

end TernarySextic
