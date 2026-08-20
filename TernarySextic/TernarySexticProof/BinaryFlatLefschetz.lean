import TernarySextic.TernarySexticProof.BinaryApolarGrowth
import TernarySextic.TernarySexticProof.FlatLefschetz
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Flat Lefschetz forms for the two binary flat Hilbert functions. -/

private theorem homogenizeForm_ne_zero_binaryFlat
    {d : ℕ} {f : Form d} (hf : f ≠ 0) :
    homogenizeForm f ≠ 0 := by
  intro hzero
  exact hf (homogenizeForm_injective d (by simpa using hzero))

private theorem homogenizedLinear_irreducible_binaryFlat
    {ell : Form 1} (hell : ell ≠ 0) :
    Irreducible (homogenizeForm ell) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (homogenizeForm_isHomogeneous ell).totalDegree
      (homogenizeForm_ne_zero_binaryFlat hell)
  · intro x hx
    obtain ⟨i, hi⟩ := MvPolynomial.exists_coeff_ne_zero
      (homogenizeForm_ne_zero_binaryFlat hell)
    have hxdvd := hx i
    have hxne : x ≠ 0 := by
      intro hxzero
      obtain ⟨y, hy⟩ := hxdvd
      rw [hxzero, zero_mul] at hy
      exact hi hy
    exact isUnit_iff_ne_zero.mpr hxne

private theorem linearIndependent_pair_of_det_ne_zero
    {q : Fin 2 → Form 1} (hq : LinearIndependent ℝ q)
    (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    LinearIndependent ℝ
      ![a • q 0 + b • q 1, c • q 0 + d • q 1] := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  let s : Fin 2 → ℝ :=
    ![r 0 * a + r 1 * c, r 0 * b + r 1 * d]
  have hs : ∑ j : Fin 2, s j • q j = 0 := by
    rw [Fin.sum_univ_two] at hr ⊢
    rw [← hr]
    simp [s]
    module
  have hs0 := Fintype.linearIndependent_iff.mp hq s hs (0 : Fin 2)
  have hs1 := Fintype.linearIndependent_iff.mp hq s hs (1 : Fin 2)
  have hr0det : r 0 * (a * d - b * c) = 0 := by
    dsimp [s] at hs0 hs1
    linear_combination d * hs0 - c * hs1
  have hr1det : r 1 * (a * d - b * c) = 0 := by
    dsimp [s] at hs0 hs1
    linear_combination a * hs1 - b * hs0
  have hr0 : r 0 = 0 := (mul_eq_zero.mp hr0det).resolve_right hdet
  have hr1 : r 1 = 0 := (mul_eq_zero.mp hr1det).resolve_right hdet
  fin_cases i
  · exact hr0
  · exact hr1

/-- A nonzero binary form of degree at most three has an essential linear
form which is not one of its homogeneous linear factors. -/
private theorem exists_essentialLinear_not_dvd_binaryForm
    {d : ℕ} (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2)
    (f : Form d) (hf : f ≠ 0) (hd : d < 4) :
    ∃ ell : W, (ell : Form 1) ≠ 0 ∧
      ¬ homogenizeForm (ell : Form 1) ∣ homogenizeForm f := by
  letI : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let B : Module.Basis (Fin 2) ℝ W :=
    Module.finBasisOfFinrankEq ℝ W hW
  let q : Fin 2 → Form 1 := fun i ↦ (B i).1
  have hq : LinearIndependent ℝ q :=
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let ell₀ : W := B 0
  let ell₁ : W := B 1
  let ell₂ : W := B 0 + B 1
  let ell₃ : W := B 0 + (2 : ℝ) • B 1
  have hLI01 : LinearIndependent ℝ
      ![(ell₀ : Form 1), (ell₁ : Form 1)] := by
    simpa [ell₀, ell₁, q] using
      linearIndependent_pair_of_det_ne_zero hq 1 0 0 1 (by norm_num)
  have hLI02 : LinearIndependent ℝ
      ![(ell₀ : Form 1), (ell₂ : Form 1)] := by
    simpa [ell₀, ell₂, q] using
      linearIndependent_pair_of_det_ne_zero hq 1 0 1 1 (by norm_num)
  have hLI03 : LinearIndependent ℝ
      ![(ell₀ : Form 1), (ell₃ : Form 1)] := by
    simpa [ell₀, ell₃, q] using
      linearIndependent_pair_of_det_ne_zero hq 1 0 1 2 (by norm_num)
  have hLI12 : LinearIndependent ℝ
      ![(ell₁ : Form 1), (ell₂ : Form 1)] := by
    simpa [ell₁, ell₂, q] using
      linearIndependent_pair_of_det_ne_zero hq 0 1 1 1 (by norm_num)
  have hLI13 : LinearIndependent ℝ
      ![(ell₁ : Form 1), (ell₃ : Form 1)] := by
    simpa [ell₁, ell₃, q] using
      linearIndependent_pair_of_det_ne_zero hq 0 1 1 2 (by norm_num)
  have hLI23 : LinearIndependent ℝ
      ![(ell₂ : Form 1), (ell₃ : Form 1)] := by
    simpa [ell₂, ell₃, q] using
      linearIndependent_pair_of_det_ne_zero hq 1 1 1 2 (by norm_num)
  have hell₀ : (ell₀ : Form 1) ≠ 0 :=
    LinearIndependent.ne_zero 0 hLI01
  have hell₁ : (ell₁ : Form 1) ≠ 0 :=
    LinearIndependent.ne_zero 1 hLI01
  have hell₂ : (ell₂ : Form 1) ≠ 0 :=
    LinearIndependent.ne_zero 1 hLI02
  have hell₃ : (ell₃ : Form 1) ≠ 0 :=
    LinearIndependent.ne_zero 1 hLI03
  by_contra hnone
  have hall : ∀ ell : W, (ell : Form 1) ≠ 0 →
      homogenizeForm (ell : Form 1) ∣ homogenizeForm f := by
    intro ell hell
    by_contra hnot
    exact hnone ⟨ell, hell, hnot⟩
  let L₀ := homogenizeForm (ell₀ : Form 1)
  let L₁ := homogenizeForm (ell₁ : Form 1)
  let L₂ := homogenizeForm (ell₂ : Form 1)
  let L₃ := homogenizeForm (ell₃ : Form 1)
  let F := homogenizeForm f
  have hd₀ : L₀ ∣ F := hall ell₀ hell₀
  have hd₁ : L₁ ∣ F := hall ell₁ hell₁
  have hd₂ : L₂ ∣ F := hall ell₂ hell₂
  have hd₃ : L₃ ∣ F := hall ell₃ hell₃
  have hrel01 : IsRelPrime L₀ L₁ := by
    simpa [L₀, L₁] using homogenizedLinearPair_isRelPrime hLI01
  have hrel02 : IsRelPrime L₀ L₂ := by
    simpa [L₀, L₂] using homogenizedLinearPair_isRelPrime hLI02
  have hrel03 : IsRelPrime L₀ L₃ := by
    simpa [L₀, L₃] using homogenizedLinearPair_isRelPrime hLI03
  have hrel12 : IsRelPrime L₁ L₂ := by
    simpa [L₁, L₂] using homogenizedLinearPair_isRelPrime hLI12
  have hrel13 : IsRelPrime L₁ L₃ := by
    simpa [L₁, L₃] using homogenizedLinearPair_isRelPrime hLI13
  have hrel23 : IsRelPrime L₂ L₃ := by
    simpa [L₂, L₃] using homogenizedLinearPair_isRelPrime hLI23
  have hd01 : L₀ * L₁ ∣ F := hrel01.mul_dvd hd₀ hd₁
  have hd012 : (L₀ * L₁) * L₂ ∣ F :=
    (hrel02.mul_left hrel12).mul_dvd hd01 hd₂
  have hd0123 : ((L₀ * L₁) * L₂) * L₃ ∣ F :=
    ((hrel03.mul_left hrel13).mul_left hrel23).mul_dvd hd012 hd₃
  have hL₀ne : L₀ ≠ 0 := homogenizeForm_ne_zero_binaryFlat hell₀
  have hL₁ne : L₁ ≠ 0 := homogenizeForm_ne_zero_binaryFlat hell₁
  have hL₂ne : L₂ ≠ 0 := homogenizeForm_ne_zero_binaryFlat hell₂
  have hL₃ne : L₃ ≠ 0 := homogenizeForm_ne_zero_binaryFlat hell₃
  have hprodNe : ((L₀ * L₁) * L₂) * L₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hL₀ne hL₁ne) hL₂ne) hL₃ne
  have hprodHom : (((L₀ * L₁) * L₂) * L₃).IsHomogeneous 4 := by
    simpa [L₀, L₁, L₂, L₃] using
      (((homogenizeForm_isHomogeneous (ell₀ : Form 1)).mul
        (homogenizeForm_isHomogeneous (ell₁ : Form 1))).mul
        (homogenizeForm_isHomogeneous (ell₂ : Form 1))).mul
        (homogenizeForm_isHomogeneous (ell₃ : Form 1))
  have hprodDegree : (((L₀ * L₁) * L₂) * L₃).totalDegree = 4 :=
    hprodHom.totalDegree hprodNe
  have hFne : F ≠ 0 := homogenizeForm_ne_zero_binaryFlat hf
  have hFdegree : F.totalDegree = d := by
    exact (homogenizeForm_isHomogeneous f).totalDegree hFne
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd0123 hFne
  rw [hprodDegree, hFdegree] at hle
  omega

private theorem mem_span_singleton_of_homogenize_dvd
    {d : ℕ} {f g : Form d} (hf : f ≠ 0)
    (hdiv : homogenizeForm f ∣ homogenizeForm g) :
    g ∈ ℝ ∙ f := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨a, ha⟩ := hdiv
  have hFne : homogenizeForm f ≠ 0 :=
    homogenizeForm_ne_zero_binaryFlat hf
  have hGne : homogenizeForm g ≠ 0 :=
    homogenizeForm_ne_zero_binaryFlat hg
  have hane : a ≠ 0 := by
    intro hazero
    apply hGne
    rw [ha, hazero, mul_zero]
  have hFdegree : (homogenizeForm f).totalDegree = d :=
    (homogenizeForm_isHomogeneous f).totalDegree hFne
  have hGdegree : (homogenizeForm g).totalDegree = d :=
    (homogenizeForm_isHomogeneous g).totalDegree hGne
  have hmulDegree := MvPolynomial.totalDegree_mul_of_isDomain hFne hane
  rw [← ha, hFdegree, hGdegree] at hmulDegree
  have hadegree : a.totalDegree = 0 := by omega
  have haC : a = MvPolynomial.C (a.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hadegree
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a.coeff 0, ?_⟩
  apply Subtype.ext
  have hdehom := congrArg dehomogenizeHomPoly ha
  have hC : dehomogenizeHomPoly (MvPolynomial.C (a.coeff 0)) =
      MvPolynomial.C (a.coeff 0) := by
    simp [dehomogenizeHomPoly]
  rw [map_mul, dehomogenize_homogenizeForm, haC, hC,
    dehomogenize_homogenizeForm] at hdehom
  simpa [MvPolynomial.smul_eq_C_mul, mul_comm] using hdehom.symm

private theorem exists_nonzero_span_of_finrank_eq_one
    {d : ℕ} (Q : Submodule ℝ (Form d))
    (hQ : Module.finrank ℝ Q = 1) :
    ∃ f : Form d, f ≠ 0 ∧ Q = ℝ ∙ f := by
  have hQne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot] at hQ
    simp at hQ
  obtain ⟨f, hfQ, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  refine ⟨f, hf, ?_⟩
  have hle : ℝ ∙ f ≤ Q := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl
    exact hfQ
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_singleton hf, hQ])).symm

private theorem submoduleProduct_span_singleton_eq_restrictedRange
    {a b : ℕ} (f : Form a) (W : Submodule ℝ (Form b)) :
    submoduleProduct (ℝ ∙ f) W =
      LinearMap.range ((formMulLeft (b := b) f).domRestrict W) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_span_singleton.mp x.1.2 with ⟨r, hr⟩
    refine ⟨r • x.2, ?_⟩
    change formMul f ((r • x.2 : W) : Form b) =
      formMul (x.1 : Form a) (x.2 : Form b)
    rw [Submodule.coe_smul, formMul_smul_right, ← hr,
      formMul_smul_left]
  · rintro _ ⟨g, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f) g.2

private theorem binaryProduct_eq_cubicKernel_of_flat22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2)
    {q : Form 2} (hq : q ≠ 0)
    (hQ₂ : binaryQuadraticApolarKernel lambda = ℝ ∙ q) :
    submoduleProduct (binaryQuadraticApolarKernel lambda)
        (essentialLinearSpace lambda) =
      binaryCubicApolarKernel lambda := by
  let W := essentialLinearSpace lambda
  let P := submoduleProduct (binaryQuadraticApolarKernel lambda) W
  let Q₃ := binaryCubicApolarKernel lambda
  have hW : Module.finrank ℝ W = 2 := by
    simpa [W, h1] using finrank_essentialLinearSpace lambda
  have hQ₃dim : Module.finrank ℝ Q₃ = 2 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3,
      finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1] at hdim
    simpa [Q₃] using (show Module.finrank ℝ
      (binaryCubicApolarKernel lambda) = 2 by omega)
  let M := (formMulLeft (b := 1) q).domRestrict W
  have hMinj : Function.Injective M := by
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective hq hxy
  have hPdim : Module.finrank ℝ P = 2 := by
    have hPrange : P = LinearMap.range M := by
      simpa [P, W, M, hQ₂] using
        submoduleProduct_span_singleton_eq_restrictedRange q W
    rw [hPrange, LinearMap.finrank_range_of_inj hMinj, hW]
  have hle : P ≤ Q₃ := by
    simpa [P, Q₃, W] using
      submoduleProduct_binaryQuadraticKernel_essential_le_cubicKernel lambda
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hPdim, hQ₃dim])

/-- The binary flat Hilbert function `(1,2,2,2,2,2,1)` admits a flat
Lefschetz form between degrees two and three. -/
theorem exists_binary_flatLefschetzForm_22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  let W := essentialLinearSpace lambda
  let Q₂ := binaryQuadraticApolarKernel lambda
  let Q₃ := binaryCubicApolarKernel lambda
  have hW : Module.finrank ℝ W = 2 := by
    simpa [W, h1] using finrank_essentialLinearSpace lambda
  have hQ₂dim : Module.finrank ℝ Q₂ = 1 := by
    have hdim := hilbert_two_add_finrank_binaryQuadraticApolarKernel lambda
    rw [h2,
      finrank_essentialQuadrics_eq_three_of_hilbert_one_eq_two lambda h1]
      at hdim
    simpa [Q₂] using (show Module.finrank ℝ
      (binaryQuadraticApolarKernel lambda) = 1 by omega)
  obtain ⟨q, hq, hQ₂span⟩ :=
    exists_nonzero_span_of_finrank_eq_one Q₂ hQ₂dim
  obtain ⟨ellW, hell, hellNotDvd⟩ :=
    exists_essentialLinear_not_dvd_binaryForm W hW q hq (by omega)
  let ell : Form 1 := (ellW : Form 1)
  have hQprod : submoduleProduct Q₂ W = Q₃ := by
    simpa [Q₂, Q₃, W] using
      binaryProduct_eq_cubicKernel_of_flat22 lambda h1 h3 hq
        (by simpa [Q₂] using hQ₂span)
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell
    (h2.trans h3.symm) ?_⟩
  apply le_antisymm
  · intro p hp
    change formMul p ell ∈ leftApolarKernel lambda 3 3 at hp
    have htop : p ∈ leftApolarKernel lambda 2 4 ⊔
        essentialQuadrics lambda := by
      rw [apolarKernel_sup_essentialQuadrics lambda]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨k, hk, g, hg, hkg⟩
    have hkell : formMul k ell ∈ leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel k ell hk
    have hgell : formMul g ell ∈ leftApolarKernel lambda 3 3 := by
      have hsub := (leftApolarKernel lambda 3 3).sub_mem hp hkell
      have heq : formMul p ell - formMul k ell = formMul g ell := by
        rw [← hkg, formMul_add_left]
        abel
      rwa [heq] at hsub
    have hgellEssential : formMul g ell ∈ essentialCubics lambda := by
      have hmem := formMul_mem_binaryCubics ellW.2 hg
      have heq : formMul g ell = formMul ell g := by
        apply Subtype.ext
        exact formMul_comm g ell
      rwa [heq]
    have hgellQ₃ : formMul g ell ∈ Q₃ := ⟨hgellEssential, hgell⟩
    have hgellP : formMul g ell ∈ submoduleProduct Q₂ W := by
      rw [hQprod]
      exact hgellQ₃
    have hgellRange : formMul g ell ∈
        LinearMap.range ((formMulLeft (b := 1) q).domRestrict W) := by
      rw [hQ₂span,
        submoduleProduct_span_singleton_eq_restrictedRange] at hgellP
      exact hgellP
    obtain ⟨w, hw⟩ := hgellRange
    have hdiv : homogenizeForm q ∣ homogenizeForm g * homogenizeForm ell := by
      refine ⟨homogenizeForm (w : Form 1), ?_⟩
      change formMul q (w : Form 1) = formMul g ell at hw
      have hhom := congrArg (@homogenizeForm 3) hw
      simpa [ell, mul_comm] using hhom.symm
    have hrel : IsRelPrime (homogenizeForm q) (homogenizeForm ell) := by
      have hirr := homogenizedLinear_irreducible_binaryFlat hell
      exact (hirr.isRelPrime_iff_not_dvd.mpr (by
        simpa [ell] using hellNotDvd)).symm
    have hqg : homogenizeForm q ∣ homogenizeForm g :=
      hrel.dvd_of_dvd_mul_right hdiv
    have hgspan : g ∈ ℝ ∙ q :=
      mem_span_singleton_of_homogenize_dvd hq hqg
    have hgQ₂ : g ∈ Q₂ := by
      rw [hQ₂span]
      exact hgspan
    have hgK : g ∈ leftApolarKernel lambda 2 4 := hgQ₂.2
    rw [← hkg]
    exact (leftApolarKernel lambda 2 4).add_mem hk hgK
  · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell

/-- The binary flat Hilbert function `(1,2,3,3,3,2,1)` admits a flat
Lefschetz form between degrees two and three. -/
theorem exists_binary_flatLefschetzForm_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  let W := essentialLinearSpace lambda
  let Q₃ := binaryCubicApolarKernel lambda
  have hW : Module.finrank ℝ W = 2 := by
    simpa [W, h1] using finrank_essentialLinearSpace lambda
  have hQ₃dim : Module.finrank ℝ Q₃ = 1 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3,
      finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1] at hdim
    simpa [Q₃] using (show Module.finrank ℝ
      (binaryCubicApolarKernel lambda) = 1 by omega)
  obtain ⟨q, hq, hQ₃span⟩ :=
    exists_nonzero_span_of_finrank_eq_one Q₃ hQ₃dim
  obtain ⟨ellW, hell, hellNotDvd⟩ :=
    exists_essentialLinear_not_dvd_binaryForm W hW q hq (by omega)
  let ell : Form 1 := (ellW : Form 1)
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell
    (h2.trans h3.symm) ?_⟩
  apply le_antisymm
  · intro p hp
    change formMul p ell ∈ leftApolarKernel lambda 3 3 at hp
    have htop : p ∈ leftApolarKernel lambda 2 4 ⊔
        essentialQuadrics lambda := by
      rw [apolarKernel_sup_essentialQuadrics lambda]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨k, hk, g, hg, hkg⟩
    have hkell : formMul k ell ∈ leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel k ell hk
    have hgell : formMul g ell ∈ leftApolarKernel lambda 3 3 := by
      have hsub := (leftApolarKernel lambda 3 3).sub_mem hp hkell
      have heq : formMul p ell - formMul k ell = formMul g ell := by
        rw [← hkg, formMul_add_left]
        abel
      rwa [heq] at hsub
    have hgellEssential : formMul g ell ∈ essentialCubics lambda := by
      have hmem := formMul_mem_binaryCubics ellW.2 hg
      have heq : formMul g ell = formMul ell g := by
        apply Subtype.ext
        exact formMul_comm g ell
      rwa [heq]
    have hgellQ₃ : formMul g ell ∈ Q₃ := ⟨hgellEssential, hgell⟩
    have hgellSpan : formMul g ell ∈ ℝ ∙ q := by
      rw [← hQ₃span]
      exact hgellQ₃
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgellSpan
    have hc0 : c = 0 := by
      by_contra hcne
      have hdiv : homogenizeForm ell ∣ homogenizeForm q := by
        refine ⟨MvPolynomial.C c⁻¹ * homogenizeForm g, ?_⟩
        have hhom := congrArg (@homogenizeForm 3) hc
        simp only [homogenizeForm_smul, homogenizeForm_formMul] at hhom
        calc
          homogenizeForm q = MvPolynomial.C c⁻¹ *
                (MvPolynomial.C c * homogenizeForm q) := by
            symm
            rw [← mul_assoc, ← MvPolynomial.C_mul,
              inv_mul_cancel₀ hcne]
            simp
          _ = MvPolynomial.C c⁻¹ *
                (homogenizeForm g * homogenizeForm ell) := by rw [hhom]
          _ = homogenizeForm ell *
                (MvPolynomial.C c⁻¹ * homogenizeForm g) := by ring
      exact hellNotDvd (by simpa [ell] using hdiv)
    have hgzero : g = 0 := by
      apply formMulRight_injective hell
      have hzero : formMul g ell = 0 := by
        simpa [hc0] using hc.symm
      simpa [ell] using hzero
    rw [← hkg, hgzero, add_zero]
    exact hk
  · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell

/-- Endpoint wrapper using the binary Hilbert-growth theorem. -/
theorem exists_binary_flatLefschetzForm_of_h1_two_h3_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  obtain ⟨h2, _⟩ := binary_flat_hilbert_pair_22 lambda h1 h3
  exact exists_binary_flatLefschetzForm_22 lambda h1 h2 h3

/-- Endpoint wrapper using the binary Hilbert-growth theorem. -/
theorem exists_binary_flatLefschetzForm_of_h1_two_h3_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  obtain ⟨h2, _⟩ := binary_flat_hilbert_pair_33 lambda h1 h3
  exact exists_binary_flatLefschetzForm_33 lambda h1 h2 h3

end TernarySextic
