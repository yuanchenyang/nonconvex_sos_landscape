import TernarySextic.TernarySexticProof.LinearPairProducts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Elementary rank-one classification for a `2 x 2` matrix of tagged
linear forms. -/

def linearRowScaling (v : Fin 2 → ℝ) :
    Form 1 →ₗ[ℝ] (Fin 2 → Form 1) where
  toFun d := fun i ↦ v i • d
  map_add' := by intro a b; funext i; simp [smul_add]
  map_smul' := by
    intro r a
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_smul]
    rw [mul_comm]

theorem linearRowScaling_injective_of_entry_ne_zero
    {v : Fin 2 → ℝ} {i : Fin 2} (hi : v i ≠ 0) :
    Function.Injective (linearRowScaling v) := by
  intro a b hab
  have hiab := congrFun hab i
  change v i • a = v i • b at hiab
  have hscaled := congrArg (fun z : Form 1 ↦ (v i)⁻¹ • z) hiab
  have hinv : (v i)⁻¹ * v i = 1 := inv_mul_cancel₀ hi
  simpa only [smul_smul, hinv, one_smul] using hscaled

theorem exists_smul_eq_of_pair_not_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : V} (ha : a ≠ 0)
    (hdep : ¬ LinearIndependent ℝ (![a, b] : Fin 2 → V)) :
    ∃ c : ℝ, b = c • a := by
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  rw [Fin.sum_univ_two] at hg
  have hg1 : g 1 ≠ 0 := by
    intro hz
    have hg0 : g 0 ≠ 0 := by
      fin_cases i
      · exact hi
      · exact (hi hz).elim
    rw [hz, zero_smul, add_zero] at hg
    exact ha (smul_eq_zero.mp hg |>.resolve_left hg0)
  refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
  have hs := congrArg (fun z : V ↦ (g 1)⁻¹ • z) hg
  simp only [smul_add, smul_smul, smul_zero] at hs
  have hinv : (g 1)⁻¹ * g 1 = 1 := inv_mul_cancel₀ hg1
  rw [hinv, one_smul] at hs
  calc
    b = -(((g 1)⁻¹ * g 0) • a) := eq_neg_of_add_eq_zero_right hs
    _ = (-((g 1)⁻¹ * g 0)) • a := (neg_smul _ _).symm
    _ = (-(g 1)⁻¹ * g 0) • a := by
      congr 1
      ring

def linearRowsDeterminant (m : Fin 2 → Fin 2 → Form 1) : Form 2 :=
  formMul (m 0 0) (m 1 1) - formMul (m 0 1) (m 1 0)

theorem exists_rankOne_factorization_of_linearRowsDeterminant_eq_zero
    {m : Fin 2 → Fin 2 → Form 1}
    (hmLI : LinearIndependent ℝ m)
    (hdet : linearRowsDeterminant m = 0) :
    ∃ (v : Fin 2 → ℝ) (d : Fin 2 → Form 1),
      v ≠ 0 ∧ LinearIndependent ℝ d ∧
        ∀ j i : Fin 2, m j i = v i • d j := by
  have hm0ne : m 0 ≠ 0 := LinearIndependent.ne_zero 0 hmLI
  have hm0dep : ¬ LinearIndependent ℝ (m 0) := by
    intro hm0LI
    let a : Fin 2 → Form 1 := ![m 1 1, -m 1 0]
    have haKer : a ∈ LinearMap.ker (linearPairProductMap (m 0)) := by
      rw [LinearMap.mem_ker]
      change formMul (m 0 0) (m 1 1) +
        formMul (m 0 1) (-m 1 0) = 0
      apply Subtype.ext
      have hval := congrArg Subtype.val hdet
      change (m 0 0).1 * (m 1 1).1 -
        (m 0 1).1 * (m 1 0).1 = 0 at hval
      change (m 0 0).1 * (m 1 1).1 +
        (m 0 1).1 * (-(m 1 0).1) = 0
      linear_combination hval
    have haSpan := linearPairProductMap_ker_le_koszulLine hm0LI haKer
    rw [Submodule.mem_span_singleton] at haSpan
    obtain ⟨c, hc⟩ := haSpan
    have hrow1 : m 1 = c • m 0 := by
      funext i
      fin_cases i
      · have h := congrFun hc 1
        simp [a] at h
        exact neg_injective (by simpa using h.symm)
      · have h := congrFun hc 0
        simpa [a] using h.symm
    let coeff : Fin 2 → ℝ := ![-c, 1]
    have hrel : ∑ j : Fin 2, coeff j • m j = 0 := by
      rw [Fin.sum_univ_two]
      simp [coeff, hrow1]
    have hzero := Fintype.linearIndependent_iff.mp hmLI coeff hrel (1 : Fin 2)
    simp [coeff] at hzero
  by_cases h00 : m 0 0 = 0
  · have h01 : m 0 1 ≠ 0 := by
      intro hzero
      apply hm0ne
      funext i
      fin_cases i
      · exact h00
      · exact hzero
    have h10 : m 1 0 = 0 := by
      have hval := congrArg Subtype.val hdet
      simp [linearRowsDeterminant, formMul, h00] at hval
      apply Subtype.ext
      exact mul_left_cancel₀
        (by intro hz; apply h01; apply Subtype.ext; exact hz)
        (by simpa [mul_comm] using hval)
    let v : Fin 2 → ℝ := ![0, 1]
    let d : Fin 2 → Form 1 := ![m 0 1, m 1 1]
    have hshape : ∀ j i : Fin 2, m j i = v i • d j := by
      intro j i
      fin_cases j <;> fin_cases i <;>
        simp [v, d, h00, h10]
    have hdLI : LinearIndependent ℝ d := by
      apply LinearIndependent.of_comp (linearRowScaling v)
      have hcomp : (linearRowScaling v) ∘ d = m := by
        funext j i
        exact (hshape j i).symm
      rw [hcomp]
      exact hmLI
    refine ⟨v, d, ?_, hdLI, hshape⟩
    intro hv
    have := congrFun hv (1 : Fin 2)
    simp [v] at this
  · obtain ⟨c, h01⟩ :=
      exists_smul_eq_of_pair_not_linearIndependent
        (a := m 0 0) (b := m 0 1) h00 (by
          have heq : (![m 0 0, m 0 1] : Fin 2 → Form 1) = m 0 := by
            funext i
            fin_cases i <;> rfl
          rw [heq]
          exact hm0dep)
    have h11 : m 1 1 = c • m 1 0 := by
      have hprod : formMul (m 0 0) (m 1 1) =
          formMul (m 0 1) (m 1 0) := by
        change formMul (m 0 0) (m 1 1) -
          formMul (m 0 1) (m 1 0) = 0 at hdet
        exact sub_eq_zero.mp hdet
      rw [h01, formMul_smul_left] at hprod
      have hprod' : formMul (m 0 0) (m 1 1) =
          formMul (m 0 0) (c • m 1 0) := by
        simpa [formMul_smul_right] using hprod
      apply Subtype.ext
      exact mul_left_cancel₀
        (by intro hz; apply h00; apply Subtype.ext; exact hz)
        (congrArg Subtype.val hprod')
    let v : Fin 2 → ℝ := ![1, c]
    let d : Fin 2 → Form 1 := ![m 0 0, m 1 0]
    have hshape : ∀ j i : Fin 2, m j i = v i • d j := by
      intro j i
      fin_cases j <;> fin_cases i <;>
        simp [v, d, h01, h11]
    have hdLI : LinearIndependent ℝ d := by
      apply LinearIndependent.of_comp (linearRowScaling v)
      have hcomp : (linearRowScaling v) ∘ d = m := by
        funext j i
        exact (hshape j i).symm
      rw [hcomp]
      exact hmLI
    refine ⟨v, d, ?_, hdLI, hshape⟩
    intro hv
    have := congrFun hv (0 : Fin 2)
    simp [v] at this

theorem exists_common_linear_cofactor_of_independent_linear_cross
    {d : Fin 2 → Form 1} (hdLI : LinearIndependent ℝ d)
    {A : Fin 2 → Form 2}
    (hcross : formMul (A 0) (d 1) = formMul (A 1) (d 0)) :
    ∃ ell : Form 1,
      A 0 = formMul (d 0) ell ∧ A 1 = formMul (d 1) ell := by
  let D0 := homogenizeForm (d 0)
  let D1 := homogenizeForm (d 1)
  let A0 := homogenizeForm (A 0)
  let A1 := homogenizeForm (A 1)
  have hD0ne : D0 ≠ 0 := by
    intro hz
    exact LinearIndependent.ne_zero (0 : Fin 2) hdLI
      (homogenizeForm_injective 1 (by simpa [D0] using hz))
  have hD1ne : D1 ≠ 0 := by
    intro hz
    exact LinearIndependent.ne_zero (1 : Fin 2) hdLI
      (homogenizeForm_injective 1 (by simpa [D1] using hz))
  have hcrossH : A0 * D1 = A1 * D0 := by
    have h := congrArg (@homogenizeForm 3) hcross
    simpa [A0, A1, D0, D1] using h
  have hD0dvd : D0 ∣ A0 := by
    apply (homogenizedLinearPair_isRelPrime hdLI).dvd_of_dvd_mul_left
    refine ⟨A1, ?_⟩
    calc
      D1 * A0 = A0 * D1 := mul_comm _ _
      _ = A1 * D0 := hcrossH
      _ = D0 * A1 := mul_comm _ _
  obtain ⟨B, hB⟩ := hD0dvd
  have hBdeg : B.totalDegree ≤ 1 := by
    by_cases hBzero : B = 0
    · rw [hBzero]
      simp
    · have hA0ne : A0 ≠ 0 := by
        rw [hB]
        exact mul_ne_zero hD0ne hBzero
      have hD0deg : D0.totalDegree = 1 :=
        (homogenizeForm_isHomogeneous (d 0)).totalDegree hD0ne
      have hA0deg : A0.totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (A 0)).totalDegree hA0ne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hD0ne hBzero
      rw [← hB, hD0deg, hA0deg] at hmul
      omega
  let ell : Form 1 := ⟨dehomogenizeHomPoly B, by
    rw [mem_formSpace]
    exact (totalDegree_dehomogenizeHomPoly_le B).trans hBdeg⟩
  have hA1B : A1 = D1 * B := by
    apply mul_right_cancel₀ hD0ne
    calc
      A1 * D0 = A0 * D1 := hcrossH.symm
      _ = (D0 * B) * D1 := by rw [hB]
      _ = (D1 * B) * D0 := by ring
  refine ⟨ell, ?_, ?_⟩
  · apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hB
    dsimp only [A0, D0] at h
    rw [map_mul, dehomogenize_homogenizeForm,
      dehomogenize_homogenizeForm] at h
    change (A 0).1 = (d 0).1 * dehomogenizeHomPoly B
    exact h
  · apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hA1B
    dsimp only [A1, D1] at h
    rw [map_mul, dehomogenize_homogenizeForm,
      dehomogenize_homogenizeForm] at h
    change (A 1).1 = (d 1).1 * dehomogenizeHomPoly B
    exact h

/-- If every `2 × 2` minor of a `2 × 3` matrix of tagged linear
forms vanishes, while its two rows are real-linearly independent, then
all three columns are scalar multiples of one linearly independent pair.
This is the rank-one alternative used to rule out a zero Hilbert--Burch
cross product. -/
theorem exists_rankOne_factorization_of_all_two_by_three_minors_eq_zero
    {m : Fin 2 → Fin 3 → Form 1}
    (hmLI : LinearIndependent ℝ m)
    (hminors : ∀ i k : Fin 3,
      formMul (m 0 i) (m 1 k) = formMul (m 0 k) (m 1 i)) :
    ∃ (v : Fin 3 → ℝ) (d : Fin 2 → Form 1),
      v ≠ 0 ∧ LinearIndependent ℝ d ∧
        ∀ j : Fin 2, ∀ i : Fin 3, m j i = v i • d j := by
  have hm₀ne : m 0 ≠ 0 := LinearIndependent.ne_zero 0 hmLI
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hm₀ne
  let d : Fin 2 → Form 1 := ![m 0 k, m 1 k]
  have hd₀ne : d 0 ≠ 0 := by simpa [d] using hk
  have hdLI : LinearIndependent ℝ d := by
    by_contra hdep
    obtain ⟨c, hdc⟩ := exists_smul_eq_of_pair_not_linearIndependent
      hd₀ne hdep
    have hrow₁ : m 1 = c • m 0 := by
      funext i
      have hi := hminors k i
      have hdc' : m 1 k = c • m 0 k := by simpa [d] using hdc
      rw [hdc', formMul_smul_right] at hi
      apply Subtype.ext
      have hkval : (m 0 k).1 ≠ 0 := by
        intro hz
        apply hk
        exact Subtype.ext hz
      apply mul_left_cancel₀ hkval
      have hival := congrArg Subtype.val hi
      simpa [formMul, MvPolynomial.smul_eq_C_mul, mul_comm,
        mul_left_comm, mul_assoc] using hival
    let coeff : Fin 2 → ℝ := ![-c, 1]
    have hrel : ∑ j : Fin 2, coeff j • m j = 0 := by
      rw [Fin.sum_univ_two]
      simp [coeff, hrow₁, neg_smul]
    have hzero :=
      Fintype.linearIndependent_iff.mp hmLI coeff hrel (1 : Fin 2)
    simp [coeff] at hzero
  have hfactor : ∀ i : Fin 3, ∃ c : ℝ,
      m 0 i = c • d 0 ∧ m 1 i = c • d 1 := by
    intro i
    let a : Fin 2 → Form 1 := ![m 1 i, -m 0 i]
    have haKer : a ∈ LinearMap.ker (linearPairProductMap d) := by
      rw [LinearMap.mem_ker]
      change formMul (d 0) (m 1 i) + formMul (d 1) (-m 0 i) = 0
      apply Subtype.ext
      have hi := congrArg Subtype.val (hminors k i)
      simp [d, formMul] at hi ⊢
      linear_combination hi
    have haSpan := linearPairProductMap_ker_le_koszulLine hdLI haKer
    rw [Submodule.mem_span_singleton] at haSpan
    obtain ⟨c, hc⟩ := haSpan
    refine ⟨c, ?_, ?_⟩
    · have h := congrFun hc 1
      simp [a, linearPairKoszul] at h
      exact neg_injective (by simpa using h.symm)
    · have h := congrFun hc 0
      simpa [a, linearPairKoszul] using h.symm
  choose v hv₀ hv₁ using hfactor
  have hvNe : v ≠ 0 := by
    intro hvZero
    apply hm₀ne
    funext i
    rw [hv₀ i, congrFun hvZero i]
    simp
  refine ⟨v, d, hvNe, hdLI, ?_⟩
  intro j i
  fin_cases j
  · exact hv₀ i
  · exact hv₁ i

end TernarySextic
