import TernarySextic.TernarySexticProof.ApolarHilbertBurchComplete
import TernarySextic.TernarySexticProof.HilbertBurchSyzygyDescent
import TernarySextic.TernarySexticProof.ProductSpaces

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! Primitivity of the quadratic triple in the flat `(3,3)` apolar case. -/

/-- Three tagged quadrics have a common projective linear factor.  Constants
are allowed as tagged linear forms, so homogenization also detects the line at
infinity. -/
def QuadraticTripleHasCommonLinearFactor (q : Fin 3 → Form 2) : Prop :=
  ∃ ell : Form 1, ell ≠ 0 ∧
    ∃ a : Fin 3 → Form 1, ∀ i : Fin 3, q i = formMul ell (a i)

theorem cofactor_linearIndependent_of_quadraticTriple
    {q : Fin 3 → Form 2} (hqLI : LinearIndependent ℝ q)
    {ell : Form 1} {a : Fin 3 → Form 1}
    (hq : ∀ i : Fin 3, q i = formMul ell (a i)) :
    LinearIndependent ℝ a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hqsum : ∑ j : Fin 3, c j • q j = 0 := by
    rw [show (∑ j : Fin 3, c j • q j) =
        formMul ell (∑ j : Fin 3, c j • a j) by
      apply Subtype.ext
      simp only [hq, formMul_val, Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring]
    rw [hc, formMul_zero_right]
  exact Fintype.linearIndependent_iff.mp hqLI c hqsum i

theorem span_quadraticTriple_cofactors_eq_top
    {q : Fin 3 → Form 2} (hqLI : LinearIndependent ℝ q)
    {ell : Form 1} {a : Fin 3 → Form 1}
    (hq : ∀ i : Fin 3, q i = formMul ell (a i)) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card
    (cofactor_linearIndependent_of_quadraticTriple hqLI hq)]
  simpa using finrank_form_one.symm

theorem finrank_leftApolarKernel_one_of_hilbert_eq_three
    {lambda : ApolarFunctional}
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    Module.finrank ℝ (leftApolarKernel lambda 1 5) = 0 := by
  have hrank := (apolarPairingAt lambda 1 5).finrank_range_add_finrank_ker
  rw [finrank_form_one] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 1 5)) = 3 at h1
  rw [h1] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 1 5)) = 0
  omega

private theorem commonFactor_mem_leftApolarKernel_one
    {lambda : ApolarFunctional}
    {q : Fin 3 → Form 2}
    (hqK : ∀ i : Fin 3, q i ∈ leftApolarKernel lambda 2 4)
    (hqLI : LinearIndependent ℝ q)
    {ell : Form 1} {a : Fin 3 → Form 1}
    (hq : ∀ i : Fin 3, q i = formMul ell (a i)) :
    ell ∈ leftApolarKernel lambda 1 5 := by
  have hspan : Submodule.span ℝ (Set.range a) = ⊤ :=
    span_quadraticTriple_cofactors_eq_top hqLI hq
  have hellMul : ∀ b : Form 1,
      formMul ell b ∈ leftApolarKernel lambda 2 4 := by
    intro b
    have hb : b ∈ Submodule.span ℝ (Set.range a) := by
      rw [hspan]
      trivial
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
    have hsum : ∑ i : Fin 3, c i • q i ∈
        leftApolarKernel lambda 2 4 :=
      Submodule.sum_mem _ fun i _hi ↦
        (leftApolarKernel lambda 2 4).smul_mem (c i) (hqK i)
    rw [show formMul ell b = ∑ i : Fin 3, c i • q i by
      rw [← hc]
      apply Subtype.ext
      simp only [hq, formMul_val, Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring]
    exact hsum
  rw [mem_leftApolarKernel]
  intro g
  have hg : g ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 4)) := by
    rw [submoduleProduct_top_eq_top 1 4]
    trivial
  induction hg using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      simpa [formMul, mul_assoc] using
        (mem_leftApolarKernel.mp (hellMul x.1) x.2)
  | zero => simp
  | add f g _hf _hg hfzero hgzero =>
      change lambda (ell.1 * (f.1 + g.1)) = 0
      rw [mul_add, map_add, hfzero, hgzero, add_zero]
  | smul r f _hf hfzero =>
      change lambda (ell.1 * (r • f.1)) = 0
      rw [show ell.1 * (r • f.1) = r • (ell.1 * f.1) by
        simp only [MvPolynomial.smul_eq_C_mul]
        ring]
      simp [hfzero]

/-- In essential dimension three, the flat degree-two apolar kernel cannot
have a common projective linear factor: such a factor would be a socle
element in degree one. -/
theorem degreeTwoApolarQuadrics33_no_common_linear_factor
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    ¬ QuadraticTripleHasCommonLinearFactor
      (degreeTwoApolarQuadrics33 lambda h2) := by
  rintro ⟨ell, hell, a, hq⟩
  have hellK : ell ∈ leftApolarKernel lambda 1 5 :=
    commonFactor_mem_leftApolarKernel_one
      (degreeTwoApolarQuadrics33_mem lambda h2)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
      hq
  have hbot : leftApolarKernel lambda 1 5 = ⊥ :=
    Submodule.finrank_eq_zero.mp
      (finrank_leftApolarKernel_one_of_hilbert_eq_three h1)
  rw [hbot] at hellK
  exact hell (by simpa using hellK)

private theorem dehomogenizeHomPoly_ne_zero_of_dvd_homogenizeForm_triple
    {d : ℕ} {D : HomPoly} {f : Form d}
    (hf : f ≠ 0) (hD : D ∣ homogenizeForm f) :
    dehomogenizeHomPoly D ≠ 0 := by
  intro hzero
  obtain ⟨A, hA⟩ := hD
  apply hf
  apply Subtype.ext
  have h := congrArg dehomogenizeHomPoly hA
  simp only [map_mul, dehomogenize_homogenizeForm] at h
  rw [hzero, zero_mul] at h
  simpa using h

private theorem quotient_totalDegree_eq_triple
    {F D A : HomPoly} (hF : F = D * A)
    (hFne : F ≠ 0) (hDne : D ≠ 0) :
    F.totalDegree = D.totalDegree + A.totalDegree := by
  have hAne : A ≠ 0 := by
    intro hzero
    apply hFne
    simp [hF, hzero]
  rw [hF, MvPolynomial.totalDegree_mul_of_isDomain hDne hAne]

/-- An independent quadratic triple without a common projective linear
factor is primitive in the homogeneous UFD. -/
theorem homogenizedQuadraticTriple_isPrimitive
    {q : Fin 3 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticTripleHasCommonLinearFactor q) :
    IsPrimitiveVector (fun i ↦ homogenizeForm (q i)) := by
  intro D hD
  have hq₀ne : q 0 ≠ 0 := LinearIndependent.ne_zero 0 hqLI
  have hQ₀ne : homogenizeForm (q 0) ≠ 0 := by
    intro hzero
    exact hq₀ne (homogenizeForm_injective 2 (by simpa using hzero))
  have hDne : D ≠ 0 := by
    intro hzero
    obtain ⟨A, hA⟩ := hD 0
    apply hQ₀ne
    simpa [hzero] using hA
  have hDdegreeLe : D.totalDegree ≤ 2 := by
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      (hD 0) hQ₀ne
    have hdegree : (homogenizeForm (q 0)).totalDegree = 2 :=
      (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ₀ne
    rwa [hdegree] at hle
  rcases (show D.totalDegree = 0 ∨ D.totalDegree = 1 ∨
      D.totalDegree = 2 by omega) with hdeg0 | hdeg1 | hdeg2
  · have hDC : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hcne : D.coeff 0 ≠ 0 := by
      intro hc
      apply hDne
      rw [hDC, hc]
      simp
    rw [hDC]
    exact (isUnit_iff_ne_zero.mpr hcne).map MvPolynomial.C
  · choose A hA using hD
    change ∀ i : Fin 3, homogenizeForm (q i) = D * A i at hA
    have hAdeg : ∀ i : Fin 3, (A i).totalDegree = 1 := by
      intro i
      have hqine : q i ≠ 0 := LinearIndependent.ne_zero i hqLI
      have hQine : homogenizeForm (q i) ≠ 0 := by
        intro hzero
        exact hqine (homogenizeForm_injective 2 (by simpa using hzero))
      have hdegree := quotient_totalDegree_eq_triple (hA i) hQine hDne
      have hQdeg : (homogenizeForm (q i)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q i)).totalDegree hQine
      rw [hQdeg, hdeg1] at hdegree
      omega
    let ell : Form 1 := ⟨dehomogenizeHomPoly D,
      (totalDegree_dehomogenizeHomPoly_le D).trans_eq hdeg1⟩
    let a : Fin 3 → Form 1 := fun i ↦
      ⟨dehomogenizeHomPoly (A i),
        (totalDegree_dehomogenizeHomPoly_le (A i)).trans_eq (hAdeg i)⟩
    have hellne : ell ≠ 0 := by
      intro hzero
      apply dehomogenizeHomPoly_ne_zero_of_dvd_homogenizeForm_triple
        hq₀ne ⟨A 0, hA 0⟩
      exact congrArg Subtype.val hzero
    apply (hnoCommon ⟨ell, hellne, a, ?_⟩).elim
    intro i
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly (hA i)
    simp only [map_mul, dehomogenize_homogenizeForm] at h
    simpa [ell, a, formMul] using h
  · choose A hA using hD
    change ∀ i : Fin 3, homogenizeForm (q i) = D * A i at hA
    have hAdeg : ∀ i : Fin 3, (A i).totalDegree = 0 := by
      intro i
      have hqine : q i ≠ 0 := LinearIndependent.ne_zero i hqLI
      have hQine : homogenizeForm (q i) ≠ 0 := by
        intro hzero
        exact hqine (homogenizeForm_injective 2 (by simpa using hzero))
      have hdegree := quotient_totalDegree_eq_triple (hA i) hQine hDne
      have hQdeg : (homogenizeForm (q i)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q i)).totalDegree hQine
      rw [hQdeg, hdeg2] at hdegree
      omega
    have hAC : ∀ i : Fin 3,
        A i = MvPolynomial.C ((A i).coeff 0) := fun i ↦
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hAdeg i)
    let c₀ : ℝ := (A 0).coeff 0
    let c₁ : ℝ := (A 1).coeff 0
    have hc₀ne : c₀ ≠ 0 := by
      intro hzero
      apply hQ₀ne
      rw [hA 0, hAC 0]
      simp [c₀, hzero]
    have hqSmul : q 1 = (c₁ / c₀) • q 0 := by
      apply homogenizeForm_injective 2
      rw [hA 1, homogenizeForm_smul, hA 0, hAC 0, hAC 1]
      change D * MvPolynomial.C c₁ =
        MvPolynomial.C (c₁ / c₀) * (D * MvPolynomial.C c₀)
      have hc : c₁ / c₀ * c₀ = c₁ :=
        div_mul_cancel₀ c₁ hc₀ne
      calc
        D * MvPolynomial.C c₁ =
            D * MvPolynomial.C (c₁ / c₀ * c₀) := by rw [hc]
        _ = MvPolynomial.C (c₁ / c₀) *
            (D * MvPolynomial.C c₀) := by rw [map_mul]; ring
    let coeff : Fin 3 → ℝ := ![c₁ / c₀, -1, 0]
    have hrel : ∑ i : Fin 3, coeff i • q i = 0 := by
      rw [Fin.sum_univ_three]
      simp [coeff, hqSmul, smul_smul]
    have hzero :=
      Fintype.linearIndependent_iff.mp hqLI coeff hrel (1 : Fin 3)
    simp [coeff] at hzero

/-- The quadratic basis of the essential flat `(3,3)` apolar case is
primitive after true homogenization. -/
theorem degreeTwoApolarQuadrics33_isPrimitive
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    IsPrimitiveVector
      (fun i ↦ homogenizeForm (degreeTwoApolarQuadrics33 lambda h2 i)) :=
  homogenizedQuadraticTriple_isPrimitive
    (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
    (degreeTwoApolarQuadrics33_no_common_linear_factor lambda h1 h2)

end TernarySextic
