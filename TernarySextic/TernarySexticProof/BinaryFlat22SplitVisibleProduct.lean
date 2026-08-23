import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticRangeLoss
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationQuadraticChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The split-real visible-product calculation in flat `(2,2)`

After putting the binary complete intersection in the split chart
`e = z`, `q = x*y`, invisibility of the extra point-vanishing quadratic
reduces to the elementary condition `B*y ⊆ B*x` on a space of linear
cofactors.  The lemma below proves that condition forces `B = 0`.  It is
stated without coordinates: the only input is independence of `x,y`.
-/

/-- No nonzero space of linear forms can satisfy `B*y ⊆ B*x` when
`x,y` are independent.  The proof uses the exact degree-one Koszul kernel
of the pair `(x,y)`, so it avoids a separate polynomial divisibility API. -/
theorem linearSubmodule_eq_bot_of_mul_right_le_mul_right
    (x y : Form 1) (hxy : LinearIndependent ℝ ![x, y])
    (B : Submodule ℝ (Form 1))
    (hstable : ∀ b : Form 1, b ∈ B →
      ∃ b' : Form 1, b' ∈ B ∧ formMul b y = formMul b' x) :
    B = ⊥ := by
  have hBle : B ≤ ℝ ∙ x := by
    intro b hb
    obtain ⟨b', hb'B, hbb'⟩ := hstable b hb
    let v : Fin 2 → Form 1 := ![-b', b]
    have hv : v ∈ LinearMap.ker (linearPairProductMap ![x, y]) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      have hval := congrArg Subtype.val hbb'
      simp only [formMul] at hval ⊢
      simp [linearPairProductMap, v]
      linear_combination hval
    have hvSpan := linearPairProductMap_ker_le_koszulLine hxy hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvSpan
    have hcOne := congrFun hc (1 : Fin 2)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨-c, ?_⟩
    simpa [v, linearPairKoszul] using hcOne
  apply le_antisymm
  · intro b hb
    by_contra hbzero
    have hbSpan := hBle hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbSpan
    have hcne : c ≠ 0 := by
      intro hczero
      apply hbzero
      exact (by simpa [hczero] using hc.symm)
    obtain ⟨b', hb'B, hbb'⟩ := hstable b hb
    have hb'Span := hBle hb'B
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hb'Span
    have hrel : formMul (c • x) y = formMul (d • x) x := by
      simpa [hc, hd] using hbb'
    have hcancel : c • y = d • x := by
      apply formMulLeft_injective (b := 1)
        (LinearIndependent.ne_zero (0 : Fin 2) hxy)
      simpa [formMul_smul_left, formMul_smul_right,
        formMul_comm] using hrel
    have hySpan : y ∈ ℝ ∙ x := by
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c⁻¹ * d, ?_⟩
      symm
      calc
        y = c⁻¹ • (c • y) := by simp [hcne]
        _ = c⁻¹ • (d • x) := by rw [hcancel]
        _ = (c⁻¹ * d) • x := by rw [smul_smul]
    obtain ⟨r, hyr⟩ := Submodule.mem_span_singleton.mp hySpan
    have hdep : -(r • x) + y = 0 := by rw [hyr]; abel
    have hcoeff := Fintype.linearIndependent_iff.mp hxy ![-r, 1]
      (by simpa [Fin.sum_univ_two] using hdep)
    have := hcoeff (1 : Fin 2)
    norm_num at this
  · exact bot_le

/-- A binary quadratic in `x,y` cannot also be a multiple of the transverse
linear form `e`.  This is the elementary direct-sum statement behind
reduction modulo `e` in the split chart. -/
theorem binaryQuadratic_relation_of_eq_transverseFactor
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (b c l : Form 1)
    (hb : b ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (hc : c ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (heq : formMul b y - formMul c x = formMul e l) :
    formMul b y = formMul c x := by
  obtain ⟨bc, hbc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hb
  obtain ⟨cc, hcc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hc
  have htop : Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hbase.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hlmem : l ∈ Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨lc, hlc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hlmem
  let d : Fin 6 → ℝ :=
    ![-lc 0, -lc 1, -lc 2, -cc 0, bc 0 - cc 1, bc 1]
  have hd : ∑ j : Fin 6,
      d j • exceptionalChartQuadraticBasis e x y j = 0 := by
    apply Subtype.ext
    have heqValue := congrArg Subtype.val heq
    have hbcValue := congrArg Subtype.val hbc
    have hccValue := congrArg Subtype.val hcc
    have hlcValue := congrArg Subtype.val hlc
    simp [d, exceptionalChartQuadraticBasis, Fin.sum_univ_succ,
      formMul, MvPolynomial.smul_eq_C_mul] at *
    linear_combination heqValue +
      (y.1 * hbcValue) - (x.1 * hccValue) - (e.1 * hlcValue)
  have hquadLI :=
    exceptionalChartQuadraticBasis_linearIndependent e x y hbase
  rw [Fintype.linearIndependent_iff] at hquadLI
  have hlc0 : lc 0 = 0 := by
    have := hquadLI d hd 0
    simpa [d] using this
  have hlc1 : lc 1 = 0 := by
    have := hquadLI d hd 1
    simpa [d] using this
  have hlc2 : lc 2 = 0 := by
    have := hquadLI d hd 2
    simpa [d] using this
  have hlzero : l = 0 := by
    have := hlc.symm
    simpa [Fin.sum_univ_three, hlc0, hlc1, hlc2] using this
  rw [hlzero, formMul_zero_right] at heq
  exact sub_eq_zero.mp heq

/-- In a basis `e,x,y`, the split binary quadric `x*y` is transverse to
the quadrics divisible by `e`. -/
theorem splitBinaryQuadric_not_mem_linearFactorQuadrics
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1)) :
    formMul x y ∉ linearFactorQuadrics e := by
  intro hmem
  obtain ⟨l, hl⟩ := hmem
  have hxMem : x ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)) :=
    Submodule.subset_span (Set.mem_range_self (0 : Fin 2))
  have hzeroMem : (0 : Form 1) ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)) := Submodule.zero_mem _
  have hxyZero := binaryQuadratic_relation_of_eq_transverseFactor
    e x y hbase x 0 l hxMem hzeroMem (by
      simpa using hl.symm)
  have hx : x ≠ 0 := LinearIndependent.ne_zero 1 hbase
  have hy : y ≠ 0 := LinearIndependent.ne_zero 2 hbase
  have hxval : x.1 ≠ 0 := fun hz ↦ hx (Subtype.ext hz)
  have hyval : y.1 ≠ 0 := fun hz ↦ hy (Subtype.ext hz)
  have hval := congrArg Subtype.val hxyZero
  simp only [formMul, Submodule.coe_zero, zero_mul] at hval
  exact (mul_ne_zero hxval hyval) hval

/-- If the honest homogenization of a quadratic is divisible by the
homogenization of a nonzero linear form, the quotient dehomogenizes to a
linear form.  This small descent lemma lets the split calculation use UFD
cancellation without exposing polynomial representatives afterward. -/
theorem exists_linearFactor_of_homogenize_dvd
    (e : Form 1) (he : e ≠ 0) (D : Form 2)
    (hdiv : homogenizeForm e ∣ homogenizeForm D) :
    ∃ l : Form 1, D = formMul e l := by
  obtain ⟨N, hN⟩ := hdiv
  have hEne : homogenizeForm e ≠ 0 := by
    intro hzero
    apply he
    apply homogenizeForm_injective 1
    simpa using hzero
  have hNdeg : N.totalDegree ≤ 1 := by
    by_cases hNzero : N = 0
    · simp [hNzero]
    · have hDne : homogenizeForm D ≠ 0 := by
        rw [hN]
        exact mul_ne_zero hEne hNzero
      have hEdeg : (homogenizeForm e).totalDegree = 1 :=
        (homogenizeForm_isHomogeneous e).totalDegree hEne
      have hDdeg : (homogenizeForm D).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous D).totalDegree hDne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hEne hNzero
      rw [← hN, hEdeg, hDdeg] at hmul
      omega
  let l : Form 1 := ⟨dehomogenizeHomPoly N,
    (totalDegree_dehomogenizeHomPoly_le N).trans hNdeg⟩
  refine ⟨l, ?_⟩
  apply Subtype.ext
  have h := congrArg dehomogenizeHomPoly hN
  rw [map_mul] at h
  simpa [l] using h

/-- A transverse quadratic generates the quotient of a two-dimensional
commutative-algebra evaluation kernel by the quadrics divisible by `e`.
This is the field-free split analogue of `exists_transverse_decomposition`.
-/
theorem exists_transverse_decomposition_of_commRing
    {R : Type*} [CommRing R] [Module ℝ R] [FiniteDimensional ℝ R]
    (rho₁ : Form 1 →ₗ[ℝ] R) (rho₂ : Form 2 →ₗ[ℝ] R)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₂ : Function.Surjective rho₂)
    (hR : Module.finrank ℝ R = 2)
    (e : Form 1) (he : e ≠ 0) (heKer : rho₁ e = 0)
    (g : Form 2) (hgKer : g ∈ LinearMap.ker rho₂)
    (hgTransverse : g ∉ linearFactorQuadrics e)
    (q : Form 2) (hqKer : q ∈ LinearMap.ker rho₂) :
    ∃ r : ℝ, ∃ l : Form 1,
      q = r • g + formMul e l := by
  have hDle : linearFactorQuadrics e ≤ LinearMap.ker rho₂ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change rho₂ (formMul e z) = 0
    rw [hmul, heKer, zero_mul]
  have hkerDim : Module.finrank ℝ (LinearMap.ker rho₂) = 4 := by
    have hrange : LinearMap.range rho₂ = ⊤ := LinearMap.range_eq_top.mpr hrho₂
    have hrankNullity := rho₂.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hR, finrank_form_two] at hrankNullity
    omega
  have hgne : g ≠ 0 := by
    intro hz
    apply hgTransverse
    rw [hz]
    exact (linearFactorQuadrics e).zero_mem
  have hinf : linearFactorQuadrics e ⊓ ℝ ∙ g = ⊥ := by
    rw [← disjoint_iff]
    exact Submodule.disjoint_span_singleton_of_notMem
      (s := linearFactorQuadrics e) (x := g) hgTransverse
  have hsup : linearFactorQuadrics e ⊔ ℝ ∙ g =
      LinearMap.ker rho₂ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hDle
        ((Submodule.span_singleton_le_iff_mem g _).mpr hgKer)
    · have hdim := Submodule.finrank_sup_add_finrank_inf_eq
          (linearFactorQuadrics e) (ℝ ∙ g)
      rw [hinf, finrank_bot, finrank_linearFactorQuadrics he,
        finrank_span_singleton hgne] at hdim
      omega
  have hqSup : q ∈ linearFactorQuadrics e ⊔ ℝ ∙ g := by
    rw [hsup]
    exact hqKer
  obtain ⟨d, hdD, cg, hcg, hsum⟩ := Submodule.mem_sup.mp hqSup
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcg
  obtain ⟨l, hl⟩ := hdD
  refine ⟨r, l, ?_⟩
  calc
    q = d + cg := hsum.symm
    _ = formMul e l + r • g := by
      rw [← hl, ← hr]
      rfl
    _ = r • g + formMul e l := add_comm _ _

/-- In a flat rank-two algebra, a normalized split kernel pair
`e, x*y` gives the complete quadratic-kernel decomposition automatically.
The only inputs are that both displayed generators vanish. -/
theorem exists_flat22_splitKernel_decomposition
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2)
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (heKer : flatRhoOne hflat e = 0)
    (hxyKer : formMul x y ∈ LinearMap.ker (flatRhoTwo hflat))
    (k : Form 2) (hk : k ∈ LinearMap.ker (flatRhoTwo hflat)) :
    ∃ (r : ℝ) (l : Form 1),
      k = r • formMul x y + formMul e l := by
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  apply exists_transverse_decomposition_of_commRing
    (R := FlatOperatorAlgebra hflat)
    (flatRhoOne hflat) (flatRhoTwo hflat)
      (flatRhoTwo_formMul hflat) (flatRhoTwo_surjective hflat) hR
      e (LinearIndependent.ne_zero 0 hbase) heKer
      (formMul x y) hxyKer
      (splitBinaryQuadric_not_mem_linearFactorQuadrics e x y hbase)
      k hk

/-- The normalized split cancellation on one displayed coordinate.  If the
quadratic coefficient row is decomposed as
`k_j = r_j (x*y) + e*l_j`, an equality
`sum_j u_j*k_j = u_i*y²` forces the cofactor relation
`b_i*y = (sum_j r_j b_j)*x`.

This is the explicit polynomial core of the real-split chart argument; its
hypotheses are exactly the two complete-intersection decompositions, with no
residue-algebra or dimension assumption hidden inside them. -/
theorem exists_splitCofactorRelation_of_normalized_productRelation
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hb : ∀ j : Fin 5, b j ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (u : Fin 5 → Form 3)
    (hu : ∀ j : Fin 5,
      u j = formMul e (a j) + formMul (formMul x y) (b j))
    (k : Fin 5 → Form 2) (r : Fin 5 → ℝ)
    (l : Fin 5 → Form 1)
    (hk : ∀ j : Fin 5,
      k j = r j • formMul x y + formMul e (l j))
    (i : Fin 5)
    (hrelation : ∑ j : Fin 5, formMul (u j) (k j) =
      formMul (u i) (formMul y y)) :
    ∃ beta' : Form 1,
      beta' ∈ Submodule.span ℝ (Set.range b) ∧
        formMul (b i) y = formMul beta' x := by
  classical
  let beta' : Form 1 := ∑ j : Fin 5, r j • b j
  have hbeta'Mem : beta' ∈ Submodule.span ℝ (Set.range b) := by
    apply Submodule.sum_mem
    intro j _hj
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  have hbeta'Binary : beta' ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)) := by
    apply Submodule.sum_mem
    intro j _hj
    exact Submodule.smul_mem _ _ (hb j)
  refine ⟨beta', hbeta'Mem, ?_⟩
  let E := homogenizeForm e
  let X := homogenizeForm x
  let Y := homogenizeForm y
  let D : Form 2 := formMul (b i) y - formMul beta' x
  have hhom := congrArg (@homogenizeForm 5) hrelation
  have hbigDiv : E ∣ X * Y ^ 2 * homogenizeForm D := by
    refine ⟨
      (∑ j : Fin 5, (
          homogenizeForm (a j) *
              (MvPolynomial.C (r j) * X * Y) +
            E * homogenizeForm (a j) * homogenizeForm (l j) +
            X * Y * homogenizeForm (b j) * homogenizeForm (l j))) -
        homogenizeForm (a i) * Y ^ 2, ?_⟩
    simp [D, beta', E, X, Y, hu, hk, Fin.sum_univ_five] at hhom ⊢
    linear_combination -hhom
  have hexLI : LinearIndependent ℝ (![e, x] : Fin 2 → Form 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let c' : Fin 3 → ℝ := ![c 0, c 1, 0]
    have hc' : ∑ t : Fin 3, c' t • (![e, x, y] : Fin 3 → Form 1) t = 0 := by
      simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
    have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
    fin_cases j
    · exact hz 0
    · exact hz 1
  have heyLI : LinearIndependent ℝ (![e, y] : Fin 2 → Form 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let c' : Fin 3 → ℝ := ![c 0, 0, c 1]
    have hc' : ∑ t : Fin 3, c' t • (![e, x, y] : Fin 3 → Form 1) t = 0 := by
      simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
    have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
    fin_cases j
    · exact hz 0
    · exact hz 2
  have hEX : IsRelPrime E X := by
    simpa [E, X] using homogenizedLinearPair_isRelPrime hexLI
  have hEY : IsRelPrime E Y := by
    simpa [E, Y] using homogenizedLinearPair_isRelPrime heyLI
  have hEY2D : E ∣ Y ^ 2 * homogenizeForm D := by
    apply hEX.dvd_of_dvd_mul_right
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbigDiv
  have hED : E ∣ homogenizeForm D := by
    apply hEY.pow_right.dvd_of_dvd_mul_right
    simpa [mul_assoc, mul_comm, mul_left_comm] using hEY2D
  have he : e ≠ 0 := LinearIndependent.ne_zero 0 hbase
  obtain ⟨d, hd⟩ := exists_linearFactor_of_homogenize_dvd e he D hED
  apply binaryQuadratic_relation_of_eq_transverseFactor e x y hbase
    (b i) beta' d (hb i) hbeta'Binary
  exact hd

/-- Submodule form of the normalized split cancellation.  The sole kernel
input is the standard complete-intersection statement
`K ⊆ ℝ·(x*y) + e*S₁`; membership in `span(u)*K` then supplies the
displayed coefficient row to the preceding theorem. -/
theorem exists_splitCofactorRelation_of_invisibleProduct
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hb : ∀ j : Fin 5, b j ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (u : Fin 5 → Form 3)
    (hu : ∀ j : Fin 5,
      u j = formMul e (a j) + formMul (formMul x y) (b j))
    (K : Submodule ℝ (Form 2))
    (hKdecomp : ∀ k : Form 2, k ∈ K →
      ∃ (r : ℝ) (l : Form 1),
        k = r • formMul x y + formMul e l)
    (i : Fin 5)
    (hinvisible : formMul (u i) (formMul y y) ∈
      submoduleProduct (Submodule.span ℝ (Set.range u)) K) :
    ∃ beta' : Form 1,
      beta' ∈ Submodule.span ℝ (Set.range b) ∧
        formMul (b i) y = formMul beta' x := by
  classical
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct u K] at hinvisible
  obtain ⟨k, hk, hrelation⟩ := hinvisible
  have hkMem : ∀ j : Fin 5, k j ∈ K := by
    intro j
    exact hk j (Set.mem_univ j)
  choose r l hkl using fun j : Fin 5 ↦ hKdecomp (k j) (hkMem j)
  apply exists_splitCofactorRelation_of_normalized_productRelation
    e x y hbase a b hb u hu k r l hkl i
  simpa [indexedFormMulMap_apply] using hrelation

/-- Gauge-normalize the linear cofactor row relative to a basis `(x,y,e)`.
Every `e`-component of `b_i` can be absorbed into the quadratic cofactor
`a_i`, leaving a binary linear cofactor in `span{x,y}` without changing
`u_i = e*a_i + q*b_i`. -/
theorem exists_binaryCofactorGauge_normalization
    (x y e : Form 1) (hbase : LinearIndependent ℝ ![x, y, e])
    (q : Form 2) (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (u : Fin 5 → Form 3)
    (hu : ∀ i : Fin 5,
      u i = formMul e (a i) + formMul q (b i)) :
    ∃ (a' : Fin 5 → Form 2) (beta : Fin 5 → Form 1),
      (∀ i : Fin 5,
        beta i ∈ Submodule.span ℝ (Set.range (![x, y] : Fin 2 → Form 1))) ∧
      ∀ i : Fin 5,
        u i = formMul e (a' i) + formMul q (beta i) := by
  have htop : Submodule.span ℝ
      (Set.range (![x, y, e] : Fin 3 → Form 1)) = ⊤ := by
    apply hbase.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hbmem : ∀ i : Fin 5,
      b i ∈ Submodule.span ℝ
        (Set.range (![x, y, e] : Fin 3 → Form 1)) := by
    intro i
    rw [htop]
    exact Submodule.mem_top
  choose c hc using fun i : Fin 5 ↦
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hbmem i)
  let beta : Fin 5 → Form 1 :=
    fun i ↦ c i 0 • x + c i 1 • y
  let a' : Fin 5 → Form 2 :=
    fun i ↦ a i + c i 2 • q
  refine ⟨a', beta, ?_, ?_⟩
  · intro i
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 2)))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (1 : Fin 2)))
  · intro i
    have hbi : b i = beta i + c i 2 • e := by
      have hci := (hc i).symm
      simpa [beta, Fin.sum_univ_three] using hci
    rw [hu i, hbi]
    apply Subtype.ext
    simp only [a', formMul, Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul]
    ring

/-- Cyclically rotating a displayed three-element independent family
preserves independence. -/
theorem linearIndependent_rotate_three
    (x y e : Form 1)
    (hbase : LinearIndependent ℝ (![x, y, e] : Fin 3 → Form 1)) :
    LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let c' : Fin 3 → ℝ := ![c 1, c 2, c 0]
  have hc' : ∑ t : Fin 3,
      c' t • (![x, y, e] : Fin 3 → Form 1) t = 0 := by
    simpa [c', Fin.sum_univ_three, add_assoc, add_comm, add_left_comm] using hc
  have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
  fin_cases j
  · exact hz 2
  · exact hz 0
  · exact hz 1

/-- The first two members of a displayed independent triple are
independent. -/
theorem linearIndependent_head_two_of_three
    (x y e : Form 1)
    (hbase : LinearIndependent ℝ (![x, y, e] : Fin 3 → Form 1)) :
    LinearIndependent ℝ (![x, y] : Fin 2 → Form 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let c' : Fin 3 → ℝ := ![c 0, c 1, 0]
  have hc' : ∑ t : Fin 3,
      c' t • (![x, y, e] : Fin 3 → Form 1) t = 0 := by
    simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
  have hz := Fintype.linearIndependent_iff.mp hbase c' hc'
  fin_cases j
  · exact hz 0
  · exact hz 1

/-- The exact coordinate-reduction hypothesis left in the split chart.
If every coordinate product by the extra maximal-vanishing quadratic were
globally invisible, reduction modulo the linear CI equation and cancellation
of the split quadratic would force `span(b)*y ⊆ span(b)*x`. -/
def SplitFlat22InvisibilityForcesCofactorStability
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (b : Fin 5 → Form 1) (x y : Form 1) (s : Form 2) : Prop :=
  (∀ i : Fin 5,
      formMul (admissiblePointCubics u hu i) s ∈
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) →
    ∀ beta : Form 1, beta ∈ Submodule.span ℝ (Set.range b) →
      ∃ beta' : Form 1,
        beta' ∈ Submodule.span ℝ (Set.range b) ∧
          formMul beta y = formMul beta' x

/-- It is enough to perform the mod-`e`, cancel-`q` calculation on the five
displayed cofactor generators.  Linearity then extends it to their span. -/
theorem splitFlat22InvisibilityForcesCofactorStability_of_generators
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (b : Fin 5 → Form 1) (x y : Form 1) (s : Form 2)
    (hgen :
      (∀ i : Fin 5,
        formMul (admissiblePointCubics u hu i) s ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoTwo hflat))) →
      ∀ i : Fin 5, ∃ beta' : Form 1,
        beta' ∈ Submodule.span ℝ (Set.range b) ∧
          formMul (b i) y = formMul beta' x) :
    SplitFlat22InvisibilityForcesCofactorStability
      hflat u hu b x y s := by
  intro hall
  have hgenerators := hgen hall
  intro beta hbeta
  induction hbeta using Submodule.span_induction with
  | mem beta hbetaRange =>
      obtain ⟨i, rfl⟩ := hbetaRange
      exact hgenerators i
  | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      simp
  | add beta gamma _hbeta _hgamma hbeta' hgamma' =>
      obtain ⟨beta', hbeta'Mem, hbetaEq⟩ := hbeta'
      obtain ⟨gamma', hgamma'Mem, hgammaEq⟩ := hgamma'
      refine ⟨beta' + gamma',
        Submodule.add_mem _ hbeta'Mem hgamma'Mem, ?_⟩
      rw [formMul_add_left, formMul_add_left, hbetaEq, hgammaEq]
  | smul r beta _hbeta hbeta' =>
      obtain ⟨beta', hbeta'Mem, hbetaEq⟩ := hbeta'
      refine ⟨r • beta', Submodule.smul_mem _ r hbeta'Mem, ?_⟩
      rw [formMul_smul_left, formMul_smul_left, hbetaEq]

/-- The abstract stability field is automatic in the normalized split CI
chart.  Thus the remaining geometric input is only the existence of
coordinates `e,x,y` in which the quadratic kernel is
`ℝ·(x*y) + e*S₁` and the cubic row has the matching cofactor
decomposition. -/
theorem splitFlat22InvisibilityForcesCofactorStability_of_normalizedSplit
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (huAdm : IsAdmissiblePoint u)
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hb : ∀ j : Fin 5, b j ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (hu : ∀ j : Fin 5,
      admissiblePointCubics u huAdm j =
        formMul e (a j) + formMul (formMul x y) (b j))
    (hKdecomp : ∀ k : Form 2,
      k ∈ LinearMap.ker (flatRhoTwo hflat) →
        ∃ (r : ℝ) (l : Form 1),
          k = r • formMul x y + formMul e l) :
    SplitFlat22InvisibilityForcesCofactorStability
      hflat u huAdm b x y (formMul y y) := by
  apply splitFlat22InvisibilityForcesCofactorStability_of_generators
  intro hall i
  exact exists_splitCofactorRelation_of_invisibleProduct
    e x y hbase a b hb (admissiblePointCubics u huAdm) hu
      (LinearMap.ker (flatRhoTwo hflat)) hKdecomp i (hall i)

/-- Rank-two specialization: the kernel-decomposition hypothesis in the
preceding theorem follows from the two normalized split CI equations. -/
theorem splitFlat22InvisibilityForcesCofactorStability_of_splitKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2)
    (u : RankFiveVec) (huAdm : IsAdmissiblePoint u)
    (e x y : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (heKer : flatRhoOne hflat e = 0)
    (hxyKer : formMul x y ∈ LinearMap.ker (flatRhoTwo hflat))
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hb : ∀ j : Fin 5, b j ∈ Submodule.span ℝ
      (Set.range (![x, y] : Fin 2 → Form 1)))
    (hu : ∀ j : Fin 5,
      admissiblePointCubics u huAdm j =
        formMul e (a j) + formMul (formMul x y) (b j)) :
    SplitFlat22InvisibilityForcesCofactorStability
      hflat u huAdm b x y (formMul y y) := by
  apply splitFlat22InvisibilityForcesCofactorStability_of_normalizedSplit
    hflat u huAdm e x y hbase a b hb hu
  intro k hk
  exact exists_flat22_splitKernel_decomposition
    hflat hR e x y hbase heKer hxyKer k hk

/-- Linear-map form of the canonical split reduction.  In coordinates this
map is: reduce a quintic modulo `e`, cancel the common nonzero factor
`q*y`, and retain the resulting binary quadratic.  The first field records
`u_i*s ↦ b_i*y`; the second records that the globally invisible product
maps into `span(b)*x`. -/
def HasSplitFlat22ProductReductionMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (b : Fin 5 → Form 1) (x y : Form 1) (s : Form 2) : Prop :=
  ∃ reduction : Form 5 →ₗ[ℝ] Form 2,
    (∀ i : Fin 5,
      reduction (formMul (admissiblePointCubics u hu i) s) =
        formMul (b i) y) ∧
    ∀ w : Form 5,
      w ∈ submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat)) →
        ∃ beta' : Form 1,
          beta' ∈ Submodule.span ℝ (Set.range b) ∧
            reduction w = formMul beta' x

/-- A split product-reduction map gives the cofactor-stability implication
used by the visible-product theorem. -/
theorem splitFlat22InvisibilityForcesCofactorStability_of_reductionMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (b : Fin 5 → Form 1) (x y : Form 1) (s : Form 2)
    (hreduction : HasSplitFlat22ProductReductionMap
      hflat u hu b x y s) :
    SplitFlat22InvisibilityForcesCofactorStability
      hflat u hu b x y s := by
  obtain ⟨reduction, hcoordinate, himage⟩ := hreduction
  apply splitFlat22InvisibilityForcesCofactorStability_of_generators
  intro hall i
  obtain ⟨beta', hbeta'Mem, hbeta'Eq⟩ :=
    himage (formMul (admissiblePointCubics u hu i) s) (hall i)
  refine ⟨beta', hbeta'Mem, ?_⟩
  rw [← hcoordinate i, hbeta'Eq]

/-- Once the split coordinate reduction has produced cofactor stability,
gcd-freeness forces one coordinate product to be visible.  Indeed stability
annihilates the whole linear cofactor row; the CI decomposition then makes
the nonzero linear generator `e` a common factor of all five cubics. -/
theorem exists_visible_flat22_product_of_splitCofactorStability
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (e : Form 1) (q : Form 2)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (he : e.1 ≠ 0)
    (huEq : ∀ i : Fin 5,
      admissiblePointCubics u hu i =
        formMul e (a i) + formMul q (b i))
    (x y : Form 1) (hxy : LinearIndependent ℝ ![x, y])
    (s : Form 2)
    (hstable : SplitFlat22InvisibilityForcesCofactorStability
      hflat u hu b x y s) :
    ∃ i : Fin 5,
      formMul (admissiblePointCubics u hu i) s ∉
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat)) := by
  classical
  by_contra hnone
  simp only [not_exists, not_not] at hnone
  let C := Submodule.span ℝ (Set.range b)
  have hCstable : ∀ beta : Form 1, beta ∈ C →
      ∃ beta' : Form 1, beta' ∈ C ∧
        formMul beta y = formMul beta' x := by
    exact hstable hnone
  have hCbot : C = ⊥ :=
    linearSubmodule_eq_bot_of_mul_right_le_mul_right
      x y hxy C hCstable
  apply hgcdFree
  refine ⟨e, a, he, ?_⟩
  intro i
  have hbiMem : b i ∈ C :=
    Submodule.subset_span (Set.mem_range_self i)
  have hbi : b i = 0 := by
    rw [hCbot] at hbiMem
    simpa using hbiMem
  have hi := huEq i
  rw [hbi, formMul_zero_right, add_zero] at hi
  exact congrArg Subtype.val hi

/-- Exact geometric normalization input still needed at a reduced real
component.  It says that the binary `(2,2)` CI generators can be displayed
as `e` and the split quadric `x*y`, and that the cubic row has the associated
cofactor decomposition.  The cofactors are not assumed binary: gauge
normalization below makes them so automatically. -/
def HasBinaryFlat22NormalizedSplitCICharts
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 ∧
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ¬ IsNonrealFlatOperatorMaximalResidue m →
    m.asIdeal * m.asIdeal ≠ ⊥ →
      ∃ (e x y : Form 1) (a : Fin 5 → Form 2)
        (b : Fin 5 → Form 1),
        LinearIndependent ℝ (![x, y, e] : Fin 3 → Form 1) ∧
        flatRhoOne hflat e = 0 ∧
        formMul x y ∈ LinearMap.ker (flatRhoTwo hflat) ∧
        (∀ i : Fin 5,
          admissiblePointCubics u hu i =
            formMul e (a i) + formMul (formMul x y) (b i)) ∧
        flatRhoTwo hflat (formMul y y) ∈ m.asIdeal

/-- Bundle of the normalized split charts needed at all reduced real
components.  The quadratic `s` is the extra maximal-vanishing direction;
the last field is precisely the mod-`e`, cancel-`q` calculation. -/
def HasBinaryFlat22SplitCofactorStabilityCharts
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ¬ IsNonrealFlatOperatorMaximalResidue m →
    m.asIdeal * m.asIdeal ≠ ⊥ →
      ∃ (e : Form 1) (q : Form 2)
        (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
        (x y : Form 1) (s : Form 2),
        e.1 ≠ 0 ∧
          (∀ i : Fin 5,
            admissiblePointCubics u hu i =
              formMul e (a i) + formMul q (b i)) ∧
          LinearIndependent ℝ ![x, y] ∧
          flatRhoTwo hflat s ∈ m.asIdeal ∧
          SplitFlat22InvisibilityForcesCofactorStability
            hflat u hu b x y s

/-- A normalized split CI chart supplies the cofactor-stability chart with
no further lifting assumption.  Gauge normalization removes the
`e`-components of the linear cofactors; field-free transverse decomposition
then supplies every kernel coefficient needed by the product cancellation.
-/
theorem hasBinaryFlat22SplitCofactorStabilityCharts_of_normalizedSplitCI
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (hcharts : HasBinaryFlat22NormalizedSplitCICharts hflat u hu) :
    HasBinaryFlat22SplitCofactorStabilityCharts hflat u hu := by
  intro m hreal hmSq
  obtain ⟨hR, hnormalized⟩ := hcharts
  obtain ⟨e, x, y, a, b, hbase, heKer, hxyKer, huEq, hsMem⟩ :=
    hnormalized m hreal hmSq
  obtain ⟨a', beta, hbeta, huEq'⟩ :=
    exists_binaryCofactorGauge_normalization x y e hbase
      (formMul x y) a b (admissiblePointCubics u hu) huEq
  have hbase' := linearIndependent_rotate_three x y e hbase
  have hxy := linearIndependent_head_two_of_three x y e hbase
  have he : e.1 ≠ 0 := by
    intro heVal
    exact (LinearIndependent.ne_zero (2 : Fin 3) hbase) (Subtype.ext heVal)
  refine ⟨e, formMul x y, a', beta, x, y, formMul y y,
    he, huEq', hxy, hsMem, ?_⟩
  exact splitFlat22InvisibilityForcesCofactorStability_of_splitKernel
    hflat hR u hu e x y hbase' heKer hxyKer a' beta hbeta huEq'

/-- The split cofactor-stability charts supply exactly the single-coordinate
visible-product witness used by the codimension-five rank-two endpoint. -/
theorem hasBinaryFlat22QuadraticReducedRealSingleProductWitness_of_splitCharts
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hcharts : HasBinaryFlat22SplitCofactorStabilityCharts hflat u hu) :
    HasBinaryFlat22QuadraticReducedRealSingleProductWitness hflat u hu := by
  intro m hreal hmSq
  obtain ⟨e, q, a, b, x, y, s, he, huEq, hxy, hsMem, hstable⟩ :=
    hcharts m hreal hmSq
  obtain ⟨i, hi⟩ :=
    exists_visible_flat22_product_of_splitCofactorStability
      hu hgcdFree e q a b he huEq x y hxy s hstable
  exact ⟨i, s, hsMem, hi⟩

/-- Consequently the normalized split calculation closes the sole reduced
real local-gain obligation left after the nonreal and dual branches. -/
theorem hasBinaryFlat22QuadraticReducedRealLocalGainOne_of_splitCharts
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hcharts : HasBinaryFlat22SplitCofactorStabilityCharts hflat u hu) :
    HasBinaryFlat22QuadraticReducedRealLocalGainOne hflat u hu :=
  hasBinaryFlat22QuadraticReducedRealLocalGainOne_of_visibleProductWitness
    hflat u hu
      (hasBinaryFlat22QuadraticReducedRealVisibleProductWitness_of_single
        hflat u hu
          (hasBinaryFlat22QuadraticReducedRealSingleProductWitness_of_splitCharts
            hflat u hu hgcdFree hcharts))

end TernarySextic
