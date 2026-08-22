import TernarySextic.TernarySexticProof.ApolarHilbertBurch44Common
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationEvaluatedBounds
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Syzygy data for the common-factor `(2,2,3)` rank-four branch

Abstract generator data for five independent cubics of the shape
`u i = g * w i + r i • c`, where the quadrics `w i` lie in the degree-two
part of the ideal of an independent linear pair `a` and the cubic `c` is
not divisible by `g`.  The degree-one syzygies of the quadric family
`w` with vanishing `r`-weighted sum are honest linear syzygies of `u`.
Their dimension is bounded below by three, and at a real residue (a
two-dimensional kernel of linear-form evaluation) their evaluated span is
nonzero. -/

section PairProducts

/-- The span of products of an indexed family with all linear forms is the
range of the indexed product map. -/
theorem submoduleProduct_span_range_eq_range_indexedFormMulMap
    {a b n : ℕ} (q : Fin n → Form a) :
    submoduleProduct (Submodule.span ℝ (Set.range q))
        (⊤ : Submodule ℝ (Form b)) =
      LinearMap.range (indexedFormMulMap (b := b) q) := by
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct,
    Submodule.pi_top, Submodule.map_top]

theorem indexedFormMulMap_pair_eq_linearPairProductMap
    (a : Fin 2 → Form 1) :
    indexedFormMulMap (b := 1) a = linearPairProductMap a := by
  apply LinearMap.ext
  intro v
  rw [indexedFormMulMap_apply, Fin.sum_univ_two]
  rfl

theorem indexedFormMulMap_pair_eq_linearPairQuadraticProductMap
    (a : Fin 2 → Form 1) :
    indexedFormMulMap (b := 2) a = linearPairQuadraticProductMap a := by
  apply LinearMap.ext
  intro v
  rw [indexedFormMulMap_apply, Fin.sum_univ_two]
  rfl

/-- The degree-two part of the ideal of a linear pair. -/
theorem submoduleProduct_span_pair_linear_eq_range
    (a : Fin 2 → Form 1) :
    submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 1)) =
      LinearMap.range (linearPairProductMap a) := by
  rw [submoduleProduct_span_range_eq_range_indexedFormMulMap,
    indexedFormMulMap_pair_eq_linearPairProductMap]

/-- The degree-three part of the ideal of a linear pair. -/
theorem submoduleProduct_span_pair_quadratic_eq_range
    (a : Fin 2 → Form 1) :
    submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 2)) =
      LinearMap.range (linearPairQuadraticProductMap a) := by
  rw [submoduleProduct_span_range_eq_range_indexedFormMulMap,
    indexedFormMulMap_pair_eq_linearPairQuadraticProductMap]

/-- An independent linear pair has a five-dimensional space of linear
multiples. -/
theorem finrank_range_linearPairProductMap_of_linearIndependent
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ (LinearMap.range (linearPairProductMap a)) = 5 := by
  have hkoszulNe : linearPairKoszul a ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero (0 : Fin 2)
    exact LinearIndependent.ne_zero (1 : Fin 2) haLI (by
      simpa [linearPairKoszul] using hcoord)
  have hkerEq : LinearMap.ker (linearPairProductMap a) =
      ℝ ∙ linearPairKoszul a := by
    apply le_antisymm (linearPairProductMap_ker_le_koszulLine haLI)
    rw [Submodule.span_singleton_le_iff_mem]
    exact linearPairKoszul_mem_ker a
  have hker : Module.finrank ℝ
      (LinearMap.ker (linearPairProductMap a)) = 1 := by
    rw [hkerEq, finrank_span_singleton hkoszulNe]
  have hrankNullity :=
    (linearPairProductMap a).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → Form 1) = 6 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain, hker] at hrankNullity
  omega

theorem finrank_submoduleProduct_span_pair_linear
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ (submoduleProduct (Submodule.span ℝ (Set.range a))
      (⊤ : Submodule ℝ (Form 1))) = 5 := by
  rw [submoduleProduct_span_pair_linear_eq_range]
  exact finrank_range_linearPairProductMap_of_linearIndependent haLI

theorem finrank_submoduleProduct_span_pair_quadratic
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ (submoduleProduct (Submodule.span ℝ (Set.range a))
      (⊤ : Submodule ℝ (Form 2))) = 9 := by
  rw [submoduleProduct_span_pair_quadratic_eq_range]
  exact finrank_range_linearPairQuadraticProductMap haLI

/-- Multiplying the degree-two part of an ideal of linear forms by a linear
form lands in its degree-three part. -/
theorem formMul_mem_submoduleProduct_quadratic_of_mem_linear
    {A : Submodule ℝ (Form 1)} {m : Form 2}
    (hm : m ∈ submoduleProduct A (⊤ : Submodule ℝ (Form 1)))
    (ℓ : Form 1) :
    formMul m ℓ ∈ submoduleProduct A (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.span_induction
    (p := fun f _hf ↦ formMul f ℓ ∈
      submoduleProduct A (⊤ : Submodule ℝ (Form 2))) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨x, rfl⟩
    have hEq : formMul (formMul (x.1 : Form 1) (x.2 : Form 1)) ℓ =
        formMul (x.1 : Form 1) (formMul (x.2 : Form 1) ℓ) := by
      apply Subtype.ext
      exact formMul_assoc _ _ _
    rw [hEq]
    exact formMul_mem_submoduleProduct x.1.2 (by simp)
  · change formMul (0 : Form 2) ℓ ∈ _
    rw [formMul_zero_left]
    exact Submodule.zero_mem _
  · intro f g _hf _hg hf hg
    change formMul (f + g) ℓ ∈ _
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro t f _hf hf
    change formMul (t • f) ℓ ∈ _
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ t hf

/-- The cofactor of a linear-pair relation between two quadrics: if
`q₀ p₀ + q₁ p₁ = 0` with `q` independent, then `p₁ = q₀ n` and
`p₀ = -q₁ n` for a linear form `n`. -/
theorem exists_linear_cofactor_of_linearPair_relation
    {q : Fin 2 → Form 1} (hqLI : LinearIndependent ℝ q)
    {p : Fin 2 → Form 2}
    (hrel : formMul (q 0) (p 0) + formMul (q 1) (p 1) = 0) :
    ∃ n : Form 1, p 1 = formMul (q 0) n ∧ p 0 = -formMul (q 1) n := by
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  let P₀ := homogenizeForm (p 0)
  let P₁ := homogenizeForm (p 1)
  have hhom : Q₀ * P₀ + Q₁ * P₁ = 0 := by
    have h := congrArg (@homogenizeForm 3) hrel
    simpa [Q₀, Q₁, P₀, P₁] using h
  have hQ₀dvd : Q₀ ∣ P₁ := by
    apply (homogenizedLinearPair_isRelPrime hqLI).dvd_of_dvd_mul_left
    refine ⟨-P₀, ?_⟩
    linear_combination hhom
  obtain ⟨N, hN⟩ := hQ₀dvd
  have hq₀ne : q 0 ≠ 0 := LinearIndependent.ne_zero 0 hqLI
  have hQ₀ne : Q₀ ≠ 0 := by
    intro hzero
    apply hq₀ne
    apply homogenizeForm_injective 1
    simpa [Q₀] using hzero
  have hNdeg : N.totalDegree ≤ 1 := by
    by_cases hNzero : N = 0
    · simp [hNzero]
    · have hP₁ne : P₁ ≠ 0 := by
        rw [hN]
        exact mul_ne_zero hQ₀ne hNzero
      have hQ₀deg : Q₀.totalDegree = 1 :=
        (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ₀ne
      have hP₁deg : P₁.totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (p 1)).totalDegree hP₁ne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hQ₀ne hNzero
      rw [← hN, hQ₀deg, hP₁deg] at hmul
      omega
  let n : Form 1 := ⟨dehomogenizeHomPoly N,
    (totalDegree_dehomogenizeHomPoly_le N).trans hNdeg⟩
  have hp₁ : p 1 = formMul (q 0) n := by
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hN
    rw [map_mul] at h
    simpa [Q₀, P₁, n] using h
  refine ⟨n, hp₁, ?_⟩
  apply Subtype.ext
  have hval := congrArg Subtype.val hrel
  change (q 0).1 * (p 0).1 + (q 1).1 * (p 1).1 = 0 at hval
  have hq₀val : (q 0).1 ≠ 0 := by
    intro hzero
    exact hq₀ne (Subtype.ext hzero)
  have hcancel : (q 0).1 * (p 0).1 = (q 0).1 * (-formMul (q 1) n : Form 2).1 := by
    rw [hp₁] at hval
    simp only [formMul_val, Submodule.coe_neg] at hval ⊢
    linear_combination hval
  exact mul_left_cancel₀ hq₀val hcancel

/-- A two-dimensional space of linear forms is spanned by an independent
pair. -/
theorem exists_linearIndependent_pair_of_finrank_eq_two
    (W : Submodule ℝ (Form 1)) (hW : Module.finrank ℝ W = 2) :
    ∃ q : Fin 2 → Form 1, LinearIndependent ℝ q ∧
      ∀ x ∈ W, ∃ α β : ℝ, x = α • q 0 + β • q 1 := by
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 2) ℝ W) := by
    letI : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
    exact ⟨Module.finBasisOfFinrankEq ℝ W hW⟩
  let q : Fin 2 → Form 1 := fun i ↦ (b i).1
  have hqLI : LinearIndependent ℝ q :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  refine ⟨q, hqLI, ?_⟩
  intro x hx
  refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
  have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  rw [Fin.sum_univ_two] at h
  simpa [q] using h.symm

end PairProducts

/-- Abstract syzygy data for five independent cubics of the shape
`u i = g * w i + r i • c` in the common-factor `(2,2,3)` branch. -/
structure CommonFactor44SyzygyData where
  g : Form 1
  g_ne_zero : g ≠ 0
  a : Fin 2 → Form 1
  a_linearIndependent : LinearIndependent ℝ a
  c : Form 3
  c_not_dvd : ∀ q : Form 2, c ≠ formMul g q
  u : Fin 5 → Form 3
  u_linearIndependent : LinearIndependent ℝ u
  w : Fin 5 → Form 2
  r : Fin 5 → ℝ
  r_ne_zero : r ≠ 0
  u_eq : ∀ i, u i = formMul g (w i) + r i • c
  w_mem : ∀ i, w i ∈ submoduleProduct (Submodule.span ℝ (Set.range a))
    (⊤ : Submodule ℝ (Form 1))
  c_mem : c ∈ submoduleProduct (Submodule.span ℝ (Set.range a))
    (⊤ : Submodule ℝ (Form 2))

namespace CommonFactor44SyzygyData

variable (D : CommonFactor44SyzygyData)

/-- The `r`-weighted sum of a real coefficient vector. -/
def rFunctional : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun ρ := ∑ i, ρ i * D.r i
  map_add' := by
    intro ρ σ
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t ρ
    simp [Finset.mul_sum, mul_assoc]

@[simp] theorem rFunctional_apply (ρ : Fin 5 → ℝ) :
    D.rFunctional ρ = ∑ i, ρ i * D.r i := rfl

/-- Coefficient vectors with vanishing `r`-weighted sum. -/
def H : Submodule ℝ (Fin 5 → ℝ) := LinearMap.ker D.rFunctional

theorem mem_H_iff (ρ : Fin 5 → ℝ) :
    ρ ∈ D.H ↔ ∑ i, ρ i * D.r i = 0 := Iff.rfl

/-- The linear combination of the quadrics `w` with real coefficients. -/
def Q : (Fin 5 → ℝ) →ₗ[ℝ] Form 2 where
  toFun ρ := ∑ i, ρ i • D.w i
  map_add' := by
    intro ρ σ
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro t ρ
    simp [Finset.smul_sum, smul_smul]

@[simp] theorem Q_apply (ρ : Fin 5 → ℝ) :
    D.Q ρ = ∑ i, ρ i • D.w i := rfl

/-- The four-dimensional quadric space `Q(H)`. -/
def M : Submodule ℝ (Form 2) := D.H.map D.Q

/-- The `r`-weighted sum of a vector of linear forms. -/
def rCoefficientMap : (Fin 5 → Form 1) →ₗ[ℝ] Form 1 where
  toFun σ := ∑ i, D.r i • σ i
  map_add' := by
    intro σ τ
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro t σ
    simp [Finset.smul_sum, smul_comm t]

@[simp] theorem rCoefficientMap_apply (σ : Fin 5 → Form 1) :
    D.rCoefficientMap σ = ∑ i, D.r i • σ i := rfl

/-- Degree-one syzygies of the quadrics `w` with vanishing `r`-weighted
sum. -/
def S₀ : Submodule ℝ (Fin 5 → Form 1) :=
  LinearMap.ker D.rCoefficientMap ⊓
    LinearMap.ker (indexedFormMulMap (b := 1) D.w)

theorem mem_S₀_iff (σ : Fin 5 → Form 1) :
    σ ∈ D.S₀ ↔ ∑ i, D.r i • σ i = 0 ∧
      ∑ i, formMul (D.w i) (σ i) = 0 := by
  rw [S₀, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    rCoefficientMap_apply, indexedFormMulMap_apply]

/-- Linear combinations of `u` decompose along `g` and `c`. -/
theorem sum_smul_u_eq (ρ : Fin 5 → ℝ) :
    ∑ i, ρ i • D.u i = formMul D.g (D.Q ρ) + D.rFunctional ρ • D.c := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add,
    formMul_val, Q_apply, rFunctional_apply, D.u_eq,
    MvPolynomial.smul_eq_C_mul, map_sum, map_mul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- `Q` is injective on `H`. -/
theorem eq_zero_of_mem_H_of_Q_eq_zero {ρ : Fin 5 → ℝ}
    (hρ : ρ ∈ D.H) (hQ : D.Q ρ = 0) : ρ = 0 := by
  have hsum : ∑ i, ρ i • D.u i = 0 := by
    rw [D.sum_smul_u_eq, hQ, formMul_zero_right]
    have hr : D.rFunctional ρ = 0 := hρ
    rw [hr, zero_smul, add_zero]
  have hLI := D.u_linearIndependent
  rw [Fintype.linearIndependent_iff] at hLI
  funext i
  exact hLI ρ hsum i

theorem finrank_H : Module.finrank ℝ D.H = 4 := by
  have hrankNullity := D.rFunctional.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by
    rw [Module.finrank_pi_fintype]
    simp
  have hrangeLe : Module.finrank ℝ (LinearMap.range D.rFunctional) ≤ 1 := by
    simpa using (LinearMap.range D.rFunctional).finrank_le
  have hrangeNe : LinearMap.range D.rFunctional ≠ ⊥ := by
    intro hbot
    apply D.r_ne_zero
    funext i
    have hmem : D.rFunctional (Pi.single i 1) ∈
        LinearMap.range D.rFunctional := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot, rFunctional_apply] at hmem
    simpa [Pi.single_apply] using hmem
  have hrangePos : 0 < Module.finrank ℝ (LinearMap.range D.rFunctional) := by
    rw [Nat.pos_iff_ne_zero]
    intro hzero
    exact hrangeNe (Submodule.finrank_eq_zero.mp hzero)
  change Module.finrank ℝ (LinearMap.ker D.rFunctional) = 4
  omega

theorem finrank_M : Module.finrank ℝ D.M = 4 := by
  have hinj : Function.Injective (D.Q.domRestrict D.H) := by
    intro ρ σ hρσ
    apply Subtype.ext
    have hdiff : D.Q ((ρ : Fin 5 → ℝ) - σ) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hρσ
    exact sub_eq_zero.mp
      (D.eq_zero_of_mem_H_of_Q_eq_zero (D.H.sub_mem ρ.2 σ.2) hdiff)
  have hrange : LinearMap.range (D.Q.domRestrict D.H) = D.M :=
    LinearMap.range_domRestrict D.H D.Q
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, D.finrank_H]

theorem M_le_submoduleProduct :
    D.M ≤ submoduleProduct (Submodule.span ℝ (Set.range D.a))
      (⊤ : Submodule ℝ (Form 1)) := by
  rintro _ ⟨ρ, _hρ, rfl⟩
  rw [Q_apply]
  exact Submodule.sum_mem _ fun i _hi ↦
    Submodule.smul_mem _ _ (D.w_mem i)

theorem M_le : D.M ≤ LinearMap.range (linearPairProductMap D.a) := by
  rw [← submoduleProduct_span_pair_linear_eq_range]
  exact D.M_le_submoduleProduct

/-- Every element of `S₀` is an honest linear syzygy of `u`. -/
theorem S₀_le_ker :
    D.S₀ ≤ LinearMap.ker (indexedFormMulMap (b := 1) D.u) := by
  intro σ hσ
  obtain ⟨hr, hw⟩ := (D.mem_S₀_iff σ).mp hσ
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  have hrval := congrArg Subtype.val hr
  have hwval := congrArg Subtype.val hw
  simp only [Submodule.coe_sum, Submodule.coe_smul, formMul_val,
    MvPolynomial.smul_eq_C_mul, Submodule.coe_zero] at hrval hwval
  simp only [Submodule.coe_sum, formMul_val, D.u_eq, Submodule.coe_add,
    Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, Submodule.coe_zero]
  calc
    ∑ i, ((D.g : Poly) * (D.w i : Poly) +
        MvPolynomial.C (D.r i) * (D.c : Poly)) * (σ i : Poly) =
        (D.g : Poly) * ∑ i, (D.w i : Poly) * (σ i : Poly) +
          (D.c : Poly) * ∑ i, MvPolynomial.C (D.r i) * (σ i : Poly) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = 0 := by
      rw [hwval, hrval]
      simp

/-- The image of the `r`-kernel under the `w`-product map is `M · S₁`. -/
theorem map_ker_rCoefficientMap_eq :
    (LinearMap.ker D.rCoefficientMap).map
        (indexedFormMulMap (b := 1) D.w) =
      submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) := by
  apply le_antisymm
  · rintro _ ⟨σ, hσ, rfl⟩
    have hσ0 : ∑ i, D.r i • σ i = 0 := hσ
    let e := Module.finBasisOfFinrankEq ℝ (Form 1) finrank_form_one
    have hσval : ∀ i, (σ i : Poly) =
        ∑ k, MvPolynomial.C (e.repr (σ i) k) * (e k : Poly) := by
      intro i
      have h := congrArg Subtype.val (e.sum_repr (σ i))
      rw [Submodule.coe_sum] at h
      simpa [MvPolynomial.smul_eq_C_mul] using h.symm
    have hρ : ∀ k, (fun i ↦ e.repr (σ i) k) ∈ D.H := by
      intro k
      rw [mem_H_iff]
      have h0 : e.repr (∑ i, D.r i • σ i) k = 0 := by
        rw [hσ0]
        simp
      rw [map_sum, Finsupp.finset_sum_apply] at h0
      simpa [mul_comm] using h0
    have hEq : indexedFormMulMap (b := 1) D.w σ =
        ∑ k, formMul (D.Q (fun i ↦ e.repr (σ i) k)) (e k) := by
      apply Subtype.ext
      simp only [indexedFormMulMap_apply, Submodule.coe_sum, formMul_val,
        Q_apply, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      calc
        ∑ i, (D.w i : Poly) * (σ i : Poly) =
            ∑ i, ∑ k, MvPolynomial.C (e.repr (σ i) k) * (D.w i : Poly) *
              (e k : Poly) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [hσval i, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _hk
          ring
        _ = ∑ k, ∑ i, MvPolynomial.C (e.repr (σ i) k) * (D.w i : Poly) *
              (e k : Poly) := Finset.sum_comm
        _ = ∑ k, (∑ i, MvPolynomial.C (e.repr (σ i) k) * (D.w i : Poly)) *
              (e k : Poly) := by
          apply Finset.sum_congr rfl
          intro k _hk
          rw [Finset.sum_mul]
    rw [hEq]
    exact Submodule.sum_mem _ fun k _hk ↦
      formMul_mem_submoduleProduct (Submodule.mem_map.mpr ⟨_, hρ k, rfl⟩)
        (by simp)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨m, ℓ⟩ := x
    obtain ⟨ρ, hρ, hρx⟩ := Submodule.mem_map.mp m.2
    refine ⟨fun i ↦ ρ i • (ℓ : Form 1), ?_, ?_⟩
    · show (fun i ↦ ρ i • (ℓ : Form 1)) ∈ LinearMap.ker D.rCoefficientMap
      rw [LinearMap.mem_ker, rCoefficientMap_apply]
      have hρ0 : ∑ i, ρ i * D.r i = 0 := hρ
      simp only [smul_smul, ← Finset.sum_smul]
      rw [show ∑ i, D.r i * ρ i = 0 by simpa [mul_comm] using hρ0, zero_smul]
    · change indexedFormMulMap (b := 1) D.w _ = formMul (m : Form 2) (ℓ : Form 1)
      rw [← hρx, indexedFormMulMap_apply]
      apply Subtype.ext
      simp only [Submodule.coe_sum, formMul_val, Q_apply, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      ring

theorem finrank_ker_rCoefficientMap :
    Module.finrank ℝ (LinearMap.ker D.rCoefficientMap) = 12 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp D.r_ne_zero
  have hsurj : Function.Surjective D.rCoefficientMap := by
    intro ℓ
    refine ⟨Pi.single i ((D.r i)⁻¹ • ℓ), ?_⟩
    rw [rCoefficientMap_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hi, one_smul]
    · intro j _hj hji
      rw [Pi.single_eq_of_ne hji, smul_zero]
    · intro habs
      exact absurd (Finset.mem_univ i) habs
  have hrankNullity := D.rCoefficientMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_form_one] at hrankNullity
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain] at hrankNullity
  omega

/-- Exact rank--nullity for the `w`-product map on the `r`-kernel. -/
theorem finrank_S₀_add :
    Module.finrank ℝ D.S₀ +
      Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) =
        12 := by
  have hrange : LinearMap.range ((indexedFormMulMap (b := 1) D.w).domRestrict
      (LinearMap.ker D.rCoefficientMap)) =
      submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) := by
    rw [LinearMap.range_domRestrict]
    exact D.map_ker_rCoefficientMap_eq
  have hS₀le : D.S₀ ≤ LinearMap.ker D.rCoefficientMap := inf_le_left
  have hker : LinearMap.ker ((indexedFormMulMap (b := 1) D.w).domRestrict
      (LinearMap.ker D.rCoefficientMap)) =
      D.S₀.comap (LinearMap.ker D.rCoefficientMap).subtype := by
    ext σ
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
      S₀, Submodule.mem_inf, LinearMap.domRestrict_apply]
    exact ⟨fun h ↦ ⟨σ.2, h⟩, fun h ↦ h.2⟩
  have hkerDim : Module.finrank ℝ
      (LinearMap.ker ((indexedFormMulMap (b := 1) D.w).domRestrict
        (LinearMap.ker D.rCoefficientMap))) =
      Module.finrank ℝ D.S₀ := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hS₀le).finrank_eq
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := LinearMap.ker D.rCoefficientMap) (V₂ := Form 3)
    ((indexedFormMulMap (b := 1) D.w).domRestrict
      (LinearMap.ker D.rCoefficientMap))
  rw [hrange, hkerDim, D.finrank_ker_rCoefficientMap] at hrankNullity
  exact (add_comm _ _).trans hrankNullity

theorem submoduleProduct_M_le :
    submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) ≤
      submoduleProduct (Submodule.span ℝ (Set.range D.a))
        (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact formMul_mem_submoduleProduct_quadratic_of_mem_linear
    (D.M_le_submoduleProduct x.1.2) x.2

theorem finrank_submoduleProduct_M_le_nine :
    Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤
      9 := by
  have h := Submodule.finrank_mono D.submoduleProduct_M_le
  rwa [finrank_submoduleProduct_span_pair_quadratic D.a_linearIndependent]
    at h

theorem three_le_finrank_S₀ : 3 ≤ Module.finrank ℝ D.S₀ := by
  have h1 := D.finrank_S₀_add
  have h2 := D.finrank_submoduleProduct_M_le_nine
  omega

theorem four_le_finrank_S₀_of_product_le_eight
    (hle : Module.finrank ℝ
      (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8) :
    4 ≤ Module.finrank ℝ D.S₀ := by
  have h1 := D.finrank_S₀_add
  omega

theorem M_product_eq_of_finrank_nine
    (h9 : Module.finrank ℝ
      (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) = 9) :
    submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) =
      submoduleProduct (Submodule.span ℝ (Set.range D.a))
        (⊤ : Submodule ℝ (Form 2)) := by
  apply Submodule.eq_of_le_of_finrank_eq D.submoduleProduct_M_le
  rw [h9, finrank_submoduleProduct_span_pair_quadratic D.a_linearIndependent]

/-- At a real residue (two-dimensional kernel of linear-form evaluation)
the evaluated span of the honest linear syzygies of `u` is nonzero. -/
theorem evaluatedLinearSyzygySpan_ne_bot_of_kernel_two
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K)
    (hker : Module.finrank ℝ (LinearMap.ker rho₁) = 2) :
    evaluatedLinearSyzygySpan rho₁ D.u ≠ ⊥ := by
  intro hbot
  have hS₀ker : ∀ σ ∈ D.S₀, ∀ i, σ i ∈ LinearMap.ker rho₁ := by
    intro σ hσ i
    have hmem : linearSyzygyEvaluation rho₁ D.u ⟨σ, D.S₀_le_ker hσ⟩ ∈
        evaluatedLinearSyzygySpan rho₁ D.u :=
      Submodule.subset_span ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    rw [LinearMap.mem_ker]
    exact congrFun hmem i
  obtain ⟨q, hqLI, hqspan⟩ :=
    exists_linearIndependent_pair_of_finrank_eq_two (LinearMap.ker rho₁) hker
  let T : (Fin 5 → ℝ) × (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → Form 1) :=
    { toFun := fun p i ↦ p.1 i • q 0 + p.2 i • q 1
      map_add' := by
        intro p p'
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro t p
        funext i
        simp [smul_add, smul_smul] }
  have hT_apply : ∀ p i, T p i = p.1 i • q 0 + p.2 i • q 1 := fun _ _ ↦ rfl
  have hS₀T : D.S₀ ≤ LinearMap.range T := by
    intro σ hσ
    have hcoord : ∀ i, ∃ α β : ℝ, σ i = α • q 0 + β • q 1 :=
      fun i ↦ hqspan (σ i) (hS₀ker σ hσ i)
    choose α β hαβ using hcoord
    exact ⟨(α, β), funext fun i ↦ (hαβ i).symm⟩
  let S' := D.S₀.comap T
  have hS'dim : 3 ≤ Module.finrank ℝ S' := by
    have hmap : S'.map T = D.S₀ := by
      rw [Submodule.map_comap_eq, inf_eq_right.mpr hS₀T]
    have h := Submodule.finrank_map_le T S'
    rw [hmap] at h
    exact D.three_le_finrank_S₀.trans h
  have hS' : ∀ p ∈ S', p.1 ∈ D.H ∧ p.2 ∈ D.H ∧
      formMul (q 0) (D.Q p.1) + formMul (q 1) (D.Q p.2) = 0 := by
    intro p hp
    obtain ⟨hr, hw⟩ := (D.mem_S₀_iff (T p)).mp hp
    simp only [hT_apply] at hr hw
    have hr' : (∑ i, D.r i * p.1 i) • q 0 + (∑ i, D.r i * p.2 i) • q 1 = 0 := by
      rw [← hr]
      simp [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
    have hq := Fintype.linearIndependent_iff.mp hqLI
      ![∑ i, D.r i * p.1 i, ∑ i, D.r i * p.2 i]
      (by simpa [Fin.sum_univ_two] using hr')
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_H_iff]
      have h0 := hq 0
      simp only [Matrix.cons_val_zero] at h0
      simpa [mul_comm] using h0
    · rw [mem_H_iff]
      have h1 := hq 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      simpa [mul_comm] using h1
    · apply Subtype.ext
      have hwval := congrArg Subtype.val hw
      simp only [Submodule.coe_sum, formMul_val, Submodule.coe_add,
        Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
        Submodule.coe_zero] at hwval
      simp only [Submodule.coe_add, formMul_val, Q_apply, Submodule.coe_sum,
        Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, Submodule.coe_zero]
      rw [← hwval, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
  let N : Submodule ℝ (Form 1) :=
    D.M.comap (formMulLeft (b := 1) (q 0)) ⊓
      D.M.comap (formMulLeft (b := 1) (q 1))
  have hNdim : Module.finrank ℝ N ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have hNle : Module.finrank ℝ N ≤ 3 := by
      simpa [finrank_form_one] using N.finrank_le
    have hNtop : N = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_form_one]
      omega
    have hle : LinearMap.range (linearPairProductMap q) ≤ D.M := by
      rintro _ ⟨v, rfl⟩
      rw [linearPairProductMap_apply]
      have h0 : v 0 ∈ N := hNtop ▸ Submodule.mem_top
      have h1 : v 1 ∈ N := hNtop ▸ Submodule.mem_top
      exact D.M.add_mem h0.1 h1.2
    have h := Submodule.finrank_mono hle
    rw [finrank_range_linearPairProductMap_of_linearIndependent hqLI,
      D.finrank_M] at h
    omega
  let Θ : (Fin 5 → ℝ) × (Fin 5 → ℝ) →ₗ[ℝ] Form 2 × Form 2 :=
    (D.Q.comp (LinearMap.fst ℝ _ _)).prod (D.Q.comp (LinearMap.snd ℝ _ _))
  have hΘ_apply : ∀ p, Θ p = (D.Q p.1, D.Q p.2) := fun _ ↦ rfl
  let Ξ : Form 1 →ₗ[ℝ] Form 2 × Form 2 :=
    (-(formMulLeft (b := 1) (q 1))).prod (formMulLeft (b := 1) (q 0))
  have hΞ_apply : ∀ n, Ξ n = (-formMul (q 1) n, formMul (q 0) n) :=
    fun _ ↦ rfl
  have hΘle : S'.map Θ ≤ N.map Ξ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, hrel⟩ := hS' p hp
    obtain ⟨n, hn1, hn0⟩ :=
      exists_linear_cofactor_of_linearPair_relation hqLI
        (p := ![D.Q p.1, D.Q p.2]) (by simpa using hrel)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hn0 hn1
    refine ⟨n, ⟨?_, ?_⟩, ?_⟩
    · show formMulLeft (q 0) n ∈ D.M
      rw [formMulLeft_apply, ← hn1]
      exact ⟨p.2, h2, rfl⟩
    · show formMulLeft (q 1) n ∈ D.M
      rw [formMulLeft_apply, ← neg_neg (formMul (q 1) n), ← hn0]
      exact D.M.neg_mem ⟨p.1, h1, rfl⟩
    · rw [hΞ_apply, hΘ_apply, hn0, hn1]
  have hΘinj : Function.Injective (Θ.domRestrict S') := by
    intro p p' hpp'
    apply Subtype.ext
    have hd : Θ ((p : (Fin 5 → ℝ) × (Fin 5 → ℝ)) - p') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hpp'
    rw [hΘ_apply, Prod.mk_eq_zero] at hd
    obtain ⟨hp1, hp2, _⟩ := hS' p p.2
    obtain ⟨hp1', hp2', _⟩ := hS' p' p'.2
    have e1 := D.eq_zero_of_mem_H_of_Q_eq_zero (D.H.sub_mem hp1 hp1') hd.1
    have e2 := D.eq_zero_of_mem_H_of_Q_eq_zero (D.H.sub_mem hp2 hp2') hd.2
    exact Prod.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)
  have hdim1 : Module.finrank ℝ S' = Module.finrank ℝ (S'.map Θ) := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj hΘinj).symm
  have hdim2 : Module.finrank ℝ (S'.map Θ) ≤ Module.finrank ℝ (N.map Ξ) :=
    Submodule.finrank_mono hΘle
  have hdim3 : Module.finrank ℝ (N.map Ξ) ≤ Module.finrank ℝ N :=
    Submodule.finrank_map_le Ξ N
  omega

end CommonFactor44SyzygyData

end TernarySextic
