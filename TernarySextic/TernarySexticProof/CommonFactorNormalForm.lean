import TernarySextic.TernarySexticProof.CommonFactor
import TernarySextic.TernarySexticProof.RankOneHankel
import TernarySextic.TernarySexticProof.SymmetricProducts

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- Euclidean coefficient pairing on the five factor coordinates. -/
def coefficientDot (c d : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, c i * d i

def coefficientNormSq (c : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, (c i) ^ 2

theorem coefficientDot_comm (c d : Fin 5 → ℝ) :
    coefficientDot c d = coefficientDot d c := by
  unfold coefficientDot
  refine Finset.sum_congr rfl ?_
  intro i _hi
  ring

theorem coefficientDot_add_left (a b c : Fin 5 → ℝ) :
    coefficientDot (a + b) c = coefficientDot a c + coefficientDot b c := by
  simp [coefficientDot, add_mul, Finset.sum_add_distrib]

theorem coefficientDot_add_right (a b c : Fin 5 → ℝ) :
    coefficientDot a (b + c) = coefficientDot a b + coefficientDot a c := by
  rw [coefficientDot_comm, coefficientDot_add_left]
  simp only [coefficientDot_comm]

theorem coefficientDot_smul_left (r : ℝ) (a b : Fin 5 → ℝ) :
    coefficientDot (r • a) b = r * coefficientDot a b := by
  unfold coefficientDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp
  ring

theorem coefficientDot_smul_right (r : ℝ) (a b : Fin 5 → ℝ) :
    coefficientDot a (r • b) = r * coefficientDot a b := by
  rw [coefficientDot_comm, coefficientDot_smul_left]
  rw [coefficientDot_comm]

theorem coefficientDot_sub_left (a b c : Fin 5 → ℝ) :
    coefficientDot (a - b) c = coefficientDot a c - coefficientDot b c := by
  unfold coefficientDot
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem coefficientDot_sub_right (a b c : Fin 5 → ℝ) :
    coefficientDot a (b - c) = coefficientDot a b - coefficientDot a c := by
  rw [coefficientDot_comm, coefficientDot_sub_left]
  simp only [coefficientDot_comm]

theorem coefficientDot_self (c : Fin 5 → ℝ) :
    coefficientDot c c = coefficientNormSq c := by
  unfold coefficientDot coefficientNormSq
  congr 1
  funext i
  rw [pow_two]

theorem coefficientNormSq_pos_of_ne_zero
    (c : Fin 5 → ℝ) (hc : c ≠ 0) :
    0 < coefficientNormSq c := by
  exact sum_sq_pos_of_ne_zero c hc

/-- Coefficients of the cubic `ell^2*x` in an independent factor span.  The
membership proof is kept explicit because it is precisely what the tangent
rank-one normal form supplies. -/
def tangentCoefficientMap
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) (ell : Form 1)
    (hmem : ∀ x : Form 1,
      (formMul (formMul ell ell) x).1 ∈ spanU u) :
    Form 1 →ₗ[ℝ] (Fin 5 → ℝ) :=
  (factorCoefficientEquiv hu).symm.toLinearMap.comp ({
    toFun := fun x ↦ ⟨(formMul (formMul ell ell) x).1, hmem x⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [formMul, mul_add]
    map_smul' := by
      intro (a : ℝ) x
      apply Subtype.ext
      simp [formMul, MvPolynomial.smul_eq_C_mul]
      ring } : Form 1 →ₗ[ℝ] spanU u)

theorem relationPoly_tangentCoefficientMap
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) (ell : Form 1)
    (hmem : ∀ x : Form 1,
      (formMul (formMul ell ell) x).1 ∈ spanU u)
    (x : Form 1) :
    relationPoly u (tangentCoefficientMap hu ell hmem x) =
      (formMul (formMul ell ell) x).1 := by
  simpa [tangentCoefficientMap] using
    (relationPoly_factorCoefficientEquiv_symm hu
      ⟨(formMul (formMul ell ell) x).1, hmem x⟩)

theorem tangentCoefficientMap_injective
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) {ell : Form 1}
    (hell : ell.1 ≠ 0)
    (hmem : ∀ x : Form 1,
      (formMul (formMul ell ell) x).1 ∈ spanU u) :
    Function.Injective (tangentCoefficientMap hu ell hmem) := by
  intro x y hxy
  have hcoeff := congrArg (factorCoefficientEquiv hu) hxy
  have hprod :
      (formMul (formMul ell ell) x).1 =
        (formMul (formMul ell ell) y).1 := by
    simpa [tangentCoefficientMap] using congrArg Subtype.val hcoeff
  have hpoly : ell.1 * (ell.1 * x.1) = ell.1 * (ell.1 * y.1) := by
    simpa [formMul, mul_assoc] using hprod
  have hpoly' : ell.1 * x.1 = ell.1 * y.1 :=
    mul_left_cancel₀ hell hpoly
  exact Subtype.ext (mul_left_cancel₀ hell hpoly')

/-- Gram--Schmidt inside the two-dimensional kernel of a nonzero linear
functional.  This is the invariant replacement for choosing tangent normal
form coordinates `x,y,z`. -/
theorem exists_tangent_orthogonal_linear_forms
    (T : Form 1 →ₗ[ℝ] (Fin 5 → ℝ))
    (hT : Function.Injective T)
    (d : Module.Dual ℝ (Form 1)) (hd : d ≠ 0)
    (ell : Form 1) (hell : ell ≠ 0) (hdell : d ell = 0) :
    ∃ y z : Form 1,
      y ≠ 0 ∧ d y = 0 ∧ d z ≠ 0 ∧
      coefficientDot (T ell) (T y) = 0 ∧
      coefficientDot (T ell) (T z) = 0 ∧
      coefficientDot (T y) (T z) = 0 := by
  classical
  have hz₀ex : ∃ z₀ : Form 1, d z₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hd
    ext x
    exact hnone x
  rcases hz₀ex with ⟨z₀, hz₀⟩
  have hdrange : LinearMap.range d = ⊤ := by
    apply top_unique
    intro r _hr
    refine ⟨(r / d z₀) • z₀, ?_⟩
    rw [map_smul]
    change (r / d z₀) * d z₀ = r
    field_simp [hz₀]
  have hkerDim : Module.finrank ℝ (LinearMap.ker d) = 2 := by
    have hnullity := LinearMap.finrank_range_add_finrank_ker d
    have hdomain : Module.finrank ℝ (Form 1) = 3 := finrank_form_one
    have hrange : Module.finrank ℝ (LinearMap.range d) = 1 := by
      rw [hdrange]
      simp
    omega
  have hkerNotLe : ¬ LinearMap.ker d ≤ ℝ ∙ ell := by
    intro hle
    have hdimLe := Submodule.finrank_mono hle
    rw [hkerDim, finrank_span_singleton hell] at hdimLe
    omega
  rcases SetLike.not_le_iff_exists.mp hkerNotLe with
    ⟨y₀, hy₀ker, hy₀span⟩
  have hdy₀ : d y₀ = 0 := by
    exact hy₀ker
  have hTell : T ell ≠ 0 := by
    intro hz
    apply hell
    apply hT
    simpa using hz
  have hnellPos : 0 < coefficientNormSq (T ell) :=
    coefficientNormSq_pos_of_ne_zero (T ell) hTell
  let alpha : ℝ := coefficientDot (T ell) (T y₀) /
    coefficientNormSq (T ell)
  let y : Form 1 := y₀ - alpha • ell
  have hTy : T y = T y₀ - alpha • T ell := by
    simp [y]
  have hdy : d y = 0 := by
    simp [y, hdy₀, hdell]
  have hEllY : coefficientDot (T ell) (T y) = 0 := by
    rw [hTy, coefficientDot_sub_right, coefficientDot_smul_right,
      coefficientDot_self]
    dsimp [alpha]
    field_simp [ne_of_gt hnellPos]
    ring
  have hyne : y ≠ 0 := by
    intro hyzero
    apply hy₀span
    refine Submodule.mem_span_singleton.mpr ⟨alpha, ?_⟩
    have := sub_eq_zero.mp hyzero
    simpa [y] using this.symm
  have hTyne : T y ≠ 0 := by
    intro hz
    apply hyne
    apply hT
    simpa using hz
  have hnyPos : 0 < coefficientNormSq (T y) :=
    coefficientNormSq_pos_of_ne_zero (T y) hTyne
  let beta₀ : ℝ := coefficientDot (T ell) (T z₀) /
    coefficientNormSq (T ell)
  let beta₁ : ℝ := coefficientDot (T y) (T z₀) /
    coefficientNormSq (T y)
  let z : Form 1 := z₀ - beta₀ • ell - beta₁ • y
  have hTz : T z = T z₀ - beta₀ • T ell - beta₁ • T y := by
    simp [z]
  have hdz : d z ≠ 0 := by
    have heq : d z = d z₀ := by
      simp [z, hdell, hdy]
    rw [heq]
    exact hz₀
  have hEllZ : coefficientDot (T ell) (T z) = 0 := by
    rw [hTz, coefficientDot_sub_right, coefficientDot_sub_right,
      coefficientDot_smul_right, coefficientDot_smul_right,
      coefficientDot_self, hEllY]
    dsimp [beta₀]
    field_simp [ne_of_gt hnellPos]
    ring
  have hYEll : coefficientDot (T y) (T ell) = 0 := by
    rw [coefficientDot_comm, hEllY]
  have hYZ : coefficientDot (T y) (T z) = 0 := by
    rw [hTz, coefficientDot_sub_right, coefficientDot_sub_right,
      coefficientDot_smul_right, coefficientDot_smul_right,
      coefficientDot_self, hYEll]
    dsimp [beta₁]
    field_simp [ne_of_gt hnyPos]
    ring
  exact ⟨y, z, hyne, hdy, hdz, hEllY, hEllZ, hYZ⟩

/-- A sum of three constant-relation directions. -/
def relationTripleDirection
    (c₀ c₁ c₂ : Fin 5 → ℝ) (q n₁ n₂ : Poly) : RankFiveVec :=
  relationDirection c₀ q + relationDirection c₁ n₁ +
    relationDirection c₂ n₂

theorem relationTripleDirection_admissible
    (c₀ c₁ c₂ : Fin 5 → ℝ) {q n₁ n₂ : Poly}
    (hq : IsCubic q) (hn₁ : IsCubic n₁) (hn₂ : IsCubic n₂) :
    IsAdmissibleDirection
      (relationTripleDirection c₀ c₁ c₂ q n₁ n₂) := by
  exact isAdmissibleDirection_add
    (isAdmissibleDirection_add
      (relationDirection_admissible c₀ hq)
      (relationDirection_admissible c₁ hn₁))
    (relationDirection_admissible c₂ hn₂)

private theorem A_add_right
    (u v w : RankFiveVec) : A u (v + w) = A u v + A u w := by
  simp [A, mul_add, Finset.sum_add_distrib]

theorem A_relationTripleDirection
    (u : RankFiveVec) (c₀ c₁ c₂ : Fin 5 → ℝ)
    (q n₁ n₂ : Poly) :
    A u (relationTripleDirection c₀ c₁ c₂ q n₁ n₂) =
      relationPoly u c₀ * q + relationPoly u c₁ * n₁ +
        relationPoly u c₂ * n₂ := by
  rw [relationTripleDirection, A_add_right, A_add_right]
  rw [A_relationDirection, A_relationDirection, A_relationDirection]

theorem sigma_relationTripleDirection
    (c₀ c₁ c₂ : Fin 5 → ℝ) (q n₁ n₂ : Poly) :
    sigma (relationTripleDirection c₀ c₁ c₂ q n₁ n₂) =
      coefficientNormSq c₀ • (q ^ 2) +
      coefficientNormSq c₁ • (n₁ ^ 2) +
      coefficientNormSq c₂ • (n₂ ^ 2) +
      (2 * coefficientDot c₀ c₁) • (q * n₁) +
      (2 * coefficientDot c₀ c₂) • (q * n₂) +
      (2 * coefficientDot c₁ c₂) • (n₁ * n₂) := by
  classical
  have h₀₁ : ∑ i : Fin 5, 2 * c₀ i * c₁ i =
      2 * coefficientDot c₀ c₁ := by
    unfold coefficientDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  have h₀₂ : ∑ i : Fin 5, 2 * c₀ i * c₂ i =
      2 * coefficientDot c₀ c₂ := by
    unfold coefficientDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  have h₁₂ : ∑ i : Fin 5, 2 * c₁ i * c₂ i =
      2 * coefficientDot c₁ c₂ := by
    unfold coefficientDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  calc
    sigma (relationTripleDirection c₀ c₁ c₂ q n₁ n₂) =
        ∑ i : Fin 5,
          ((c₀ i) ^ 2 • (q ^ 2) +
          (c₁ i) ^ 2 • (n₁ ^ 2) +
          (c₂ i) ^ 2 • (n₂ ^ 2) +
          (2 * c₀ i * c₁ i) • (q * n₁) +
          (2 * c₀ i * c₂ i) • (q * n₂) +
          (2 * c₁ i * c₂ i) • (n₁ * n₂)) := by
      unfold sigma relationTripleDirection relationDirection
      refine Finset.sum_congr rfl ?_
      intro i _hi
      simp only [Pi.add_apply]
      simp [MvPolynomial.smul_eq_C_mul]
      rw [map_ofNat (MvPolynomial.C : ℝ →+* Poly) 2]
      ring
    _ = coefficientNormSq c₀ • (q ^ 2) +
        coefficientNormSq c₁ • (n₁ ^ 2) +
        coefficientNormSq c₂ • (n₂ ^ 2) +
        (2 * coefficientDot c₀ c₁) • (q * n₁) +
        (2 * coefficientDot c₀ c₂) • (q * n₂) +
        (2 * coefficientDot c₁ c₂) • (n₁ * n₂) := by
      simp_rw [Finset.sum_add_distrib]
      simp only [← Finset.sum_smul]
      rw [h₀₁, h₀₂, h₁₂]
      rfl

theorem dot_sigma_relationTripleDirection_of_pairwise_orthogonal
    {B : DotForm} (r : Poly)
    {c₀ c₁ c₂ : Fin 5 → ℝ} {q n₁ n₂ : Poly}
    (h₀₁ : coefficientDot c₀ c₁ = 0)
    (h₀₂ : coefficientDot c₀ c₂ = 0)
    (h₁₂ : coefficientDot c₁ c₂ = 0) :
    B (sigma (relationTripleDirection c₀ c₁ c₂ q n₁ n₂)) r =
      coefficientNormSq c₀ * B (q ^ 2) r +
      coefficientNormSq c₁ * B (n₁ ^ 2) r +
      coefficientNormSq c₂ * B (n₂ ^ 2) r := by
  rw [sigma_relationTripleDirection]
  simp [h₀₁, h₀₂, h₁₂]

/-- General tangent-branch contradiction: mutually orthogonal coefficient
vectors eliminate all cross energies, while the two auxiliary squares may be
isotropic rather than catalecticant-kernel elements. -/
theorem false_of_tangent_relation_certificate
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {c₀ c₁ c₂ : Fin 5 → ℝ} {q n₁ n₂ : Poly}
    (hsocp : IsSOCP B p u)
    (hq : IsCubic q) (hn₁ : IsCubic n₁) (hn₂ : IsCubic n₂)
    (hc₀ : c₀ ≠ 0)
    (h₀₁ : coefficientDot c₀ c₁ = 0)
    (h₀₂ : coefficientDot c₀ c₂ = 0)
    (h₁₂ : coefficientDot c₁ c₂ = 0)
    (hrelation : relationPoly u c₀ * q + relationPoly u c₁ * n₁ +
      relationPoly u c₂ * n₂ = 0)
    (hn₁zero : B (n₁ ^ 2) (residual p u) = 0)
    (hn₂zero : B (n₂ ^ 2) (residual p u) = 0)
    (hneg : B (q ^ 2) (residual p u) < 0) : False := by
  let v := relationTripleDirection c₀ c₁ c₂ q n₁ n₂
  have hvadm : IsAdmissibleDirection v :=
    relationTripleDirection_admissible c₀ c₁ c₂ hq hn₁ hn₂
  have hA : A u v = 0 := by
    rw [A_relationTripleDirection]
    exact hrelation
  have hnorm : 0 < coefficientNormSq c₀ :=
    sum_sq_pos_of_ne_zero c₀ hc₀
  have hsigma := dot_sigma_relationTripleDirection_of_pairwise_orthogonal
    (B := B) (q := q) (n₁ := n₁) (n₂ := n₂)
      (residual p u) h₀₁ h₀₂ h₁₂
  have hnegSigma : B (sigma v) (residual p u) < 0 := by
    rw [hsigma, hn₁zero, hn₂zero]
    nlinarith
  exact false_of_negative_curvature_direction hsocp hvadm hA hnegSigma

/-! ### The zero-contraction branch -/

private theorem finrank_comap_ge_two_of_quotient_le_one
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (Q : Submodule ℝ W)
    (hV : Module.finrank ℝ V = 3)
    (hquot : Module.finrank ℝ (W ⧸ Q) ≤ 1) :
    2 ≤ Module.finrank ℝ (Q.comap f) := by
  let g : V →ₗ[ℝ] W ⧸ Q := Q.mkQ.comp f
  have hker : LinearMap.ker g = Q.comap f := by
    ext x
    simp [g]
  have hrange : Module.finrank ℝ (LinearMap.range g) ≤ 1 := by
    exact (LinearMap.range g).finrank_le.trans hquot
  have hnullity := LinearMap.finrank_range_add_finrank_ker g
  rw [hker, hV] at hnullity
  omega

private theorem formMul_cofactor_mem_spanU
    {u : RankFiveVec} {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    {a : Form 2} (ha : a ∈ cofactorSpan h) :
    (formMul ell a).1 ∈ spanU u := by
  let mulToPoly : Form 2 →ₗ[ℝ] Poly :=
    (formSpace 3).subtype.comp (formMulLeft (b := 2) ell)
  have hle : cofactorSpan h ≤ (spanU u).comap mulToPoly := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (formMul ell (h i)).1 ∈ spanU u
    rw [← hu i]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact hle ha

private theorem formMul_ell_mem_catalecticantKernel_of_contraction_zero
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hzero : commonFactorContractionPairing
      (residualFunctional B p u) ell = 0)
    (b : Form 2) :
    (formMul ell b).1 ∈ catalecticantKernel B p u := by
  constructor
  · exact (formMul ell b).2
  · intro r hr
    let r₃ : Form 3 := ⟨r, hr⟩
    have hb : commonFactorContractionPairing
        (residualFunctional B p u) ell b = 0 := by
      exact LinearMap.congr_fun hzero b
    have hbr := congrArg (fun phi : Module.Dual ℝ (Form 3) ↦ phi r₃) hb
    simpa [commonFactorContractionPairing_apply, r₃] using hbr

/-- If contraction by the common factor vanishes, every cubic has an exact
syzygy certificate.  The proof is the finite-dimensional incidence argument:
two codimension-at-most-one conditions on ternary linears have a nonzero
common solution. -/
theorem hasSyzygyCertificate_of_mu_zero_commonFactor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0)
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (huLI : LinearIndependent ℝ u)
    (hzero : commonFactorContractionPairing
      (residualFunctional B p u) ell = 0)
    {q : Poly} (hq : IsCubic q) :
    HasSyzygyCertificate B p u q := by
  classical
  let H : Submodule ℝ (Form 2) := cofactorSpan h
  have hhLI : LinearIndependent ℝ h := cofactor_linearIndependent hu huLI
  have hHdim : Module.finrank ℝ H = 5 :=
    finrank_cofactorSpan_eq_five hhLI
  have hHquot : Module.finrank ℝ (Form 2 ⧸ H) ≤ 1 := by
    have hdim := H.finrank_quotient_add_finrank
    rw [hHdim, finrank_form_two] at hdim
    omega
  let P : Submodule ℝ (Form 1) := H.comap (formMulLeft (b := 1) ell)
  have hPdim : 2 ≤ Module.finrank ℝ P := by
    exact finrank_comap_ge_two_of_quotient_le_one
      (formMulLeft (b := 1) ell) H finrank_form_one hHquot
  let R : Submodule ℝ (Form 4) :=
    submoduleProduct H (⊤ : Submodule ℝ (Form 2))
  have hRdim : 14 ≤ Module.finrank ℝ R := by
    exact finrank_submoduleProduct_hyperplane_quadrics_ge_fourteen H hHdim
  have hRquot : Module.finrank ℝ (Form 4 ⧸ R) ≤ 1 := by
    have hdim := R.finrank_quotient_add_finrank
    have hfour := finrank_form_four
    omega
  let q₃ : Form 3 := ⟨q, hq⟩
  let Q : Submodule ℝ (Form 1) :=
    R.comap (formMulRight (a := 1) q₃)
  have hQdim : 2 ≤ Module.finrank ℝ Q := by
    exact finrank_comap_ge_two_of_quotient_le_one
      (formMulRight (a := 1) q₃) R finrank_form_one hRquot
  let PQinf : Submodule ℝ (Form 1) :=
    (P ⊓ Q : Submodule ℝ (Form 1))
  let PQsup : Submodule ℝ (Form 1) :=
    (P ⊔ Q : Submodule ℝ (Form 1))
  have hInfDim : 1 ≤ Module.finrank ℝ PQinf := by
    have hdim : Module.finrank ℝ PQsup + Module.finrank ℝ PQinf =
        Module.finrank ℝ P + Module.finrank ℝ Q := by
      simpa [PQinf, PQsup] using
        (Submodule.finrank_sup_add_finrank_inf_eq P Q)
    have hsup : Module.finrank ℝ PQsup ≤ 3 := by
      exact PQsup.finrank_le.trans_eq finrank_form_one
    omega
  have hInfNe : PQinf ≠ ⊥ := by
    intro hbot
    rw [hbot] at hInfDim
    simp at hInfDim
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hInfNe with
    ⟨a, haInf, hane⟩
  have haInf' : a ∈ (P ⊓ Q : Submodule ℝ (Form 1)) := by
    simpa [PQinf] using haInf
  have haP : a ∈ P := haInf'.1
  have haQ : a ∈ Q := haInf'.2
  have haH : formMul ell a ∈ H := haP
  have haqR : formMul a q₃ ∈ R := haQ
  rcases (mem_submoduleProduct_iff_exists_finsupp.mp haqR) with ⟨c, hc⟩
  let I := c.support
  let hs : I → Form 2 := fun j ↦ c j.1 • (j.1.1 : Form 2)
  let bs : I → Form 2 := fun j ↦ (j.1.2 : Form 2)
  have hhsH : ∀ j, hs j ∈ H := by
    intro j
    exact Submodule.smul_mem H _ j.1.1.2
  have hexp : (∑ j : I, (formMul (hs j) (bs j)).1) = a.1 * q := by
    have hsum : (∑ j : I, formMul (hs j) (bs j)) = formMul a q₃ := by
      let term : (H × (⊤ : Submodule ℝ (Form 2))) → Form 4 :=
        fun x ↦ formMul (c x • (x.1 : Form 2)) (x.2 : Form 2)
      calc
        (∑ j : I, formMul (hs j) (bs j)) = ∑ x ∈ c.support, term x := by
          have hatt := Finset.sum_attach c.support term
          simpa [I, hs, bs, term, Finset.univ_eq_attach] using hatt
        _ = c.sum (fun x r ↦
            r • formMul (x.1 : Form 2) (x.2 : Form 2)) := by
          unfold Finsupp.sum
          refine Finset.sum_congr rfl ?_
          intro x _hx
          apply Subtype.ext
          simp [term, formMul, MvPolynomial.smul_eq_C_mul]
          ring
        _ = formMul a q₃ := hc
    simpa [q₃] using congrArg Subtype.val hsum
  apply hasSyzygyCertificate_of_commonFactor_expansion
    (B := B) (p := p) (u := u) (ell := ell) (a := a)
    (h := hs) (b := bs) hell
  · intro ha0
    apply hane
    exact Subtype.ext ha0
  · intro j
    exact formMul_cofactor_mem_spanU hu (hhsH j)
  · intro j
    exact formMul_ell_mem_catalecticantKernel_of_contraction_zero hzero (bs j)
  · exact formMul_cofactor_mem_spanU hu haH
  · exact hexp

/-! ### Rank-one Hankel structure -/

def commonFactorCubicSpace
    (ell : Form 1) (H : Submodule ℝ (Form 2)) :
    Submodule ℝ (Form 3) :=
  submoduleProduct (ℝ ∙ ell) H

private theorem cofactorSpan_eq_ker_rankOne_left
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (huLI : LinearIndependent ℝ u)
    (hfocp : IsFOCP B p u)
    (F : RankOneLinearMapFactor
      (commonFactorContractionPairing (residualFunctional B p u) ell)) :
    cofactorSpan h = LinearMap.ker F.left := by
  classical
  let H : Submodule ℝ (Form 2) := cofactorSpan h
  have hHdim : Module.finrank ℝ H = 5 :=
    finrank_cofactorSpan_eq_five (cofactor_linearIndependent hu huLI)
  have hrightEx : ∃ q : Form 3, F.right q ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply F.right_ne_zero
    ext q
    exact hnone q
  rcases hrightEx with ⟨q₀, hq₀⟩
  have hHle : H ≤ LinearMap.ker F.left := by
    intro a ha
    have hDa : commonFactorContractionPairing
        (residualFunctional B p u) ell a = 0 :=
      (cofactorSpan_le_ker_commonFactorContractionPairing hu hfocp) ha
    have hval := congrArg (fun phi : Module.Dual ℝ (Form 3) ↦ phi q₀) hDa
    have hmul : F.left a * F.right q₀ = 0 := by
      simpa [F.apply_eq] using hval
    exact (mul_eq_zero.mp hmul).resolve_right hq₀
  have hleftEx : ∃ a : Form 2, F.left a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply F.left_ne_zero
    ext a
    exact hnone a
  rcases hleftEx with ⟨a₀, ha₀⟩
  have hrange : LinearMap.range F.left = ⊤ := by
    apply top_unique
    intro r _hr
    refine ⟨(r / F.left a₀) • a₀, ?_⟩
    rw [map_smul]
    change (r / F.left a₀) * F.left a₀ = r
    field_simp [ha₀]
  have hkerDim : Module.finrank ℝ (LinearMap.ker F.left) = 5 := by
    have hnullity := LinearMap.finrank_range_add_finrank_ker F.left
    have hrangeDim : Module.finrank ℝ (LinearMap.range F.left) = 1 := by
      rw [hrange]
      simp
    have htwo := finrank_form_two
    omega
  exact Submodule.eq_of_le_of_finrank_eq hHle (by rw [hHdim, hkerDim])

private theorem ker_sup_span_eq_top_of_apply_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (d : Module.Dual ℝ V) (x : V) (hx : d x ≠ 0) :
    LinearMap.ker d ⊔ ℝ ∙ x = ⊤ := by
  apply top_unique
  intro y _hy
  let c : ℝ := d y / d x
  let w : V := y - c • x
  have hw : w ∈ LinearMap.ker d := by
    change d w = 0
    simp [w, c]
    field_simp [hx]
    ring
  have hcx : c • x ∈ ℝ ∙ x :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hyEq : w + c • x = y := by simp [w]
  rw [← hyEq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hw)
    (Submodule.mem_sup_right hcx)

private theorem product_mem_cofactorSpan_of_purePower
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    {H : Submodule ℝ (Form 2)}
    (hH : H = LinearMap.ker F.left)
    {x y : Form 1} (hx : P.linear x = 0) :
    formMul x y ∈ H := by
  rw [hH, LinearMap.mem_ker]
  rw [P.quadratic_apply, hx]
  ring

private theorem binaryCubics_le_ker_rankOne_right
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F) :
    binaryCubics (LinearMap.ker P.linear) ≤ LinearMap.ker F.right := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  let phi : Form 2 →ₗ[ℝ] ℝ :=
    F.right.comp (formMulLeft (b := 2) (xq.1 : Form 1))
  have hqle : binaryQuadrics (LinearMap.ker P.linear) ≤
      LinearMap.ker phi := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    change F.right (formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1))) = 0
    rw [P.cubic_apply]
    have hx : P.linear xq.1 = 0 := xq.1.2
    rw [hx]
    ring
  exact hqle xq.2.2

def tripleProduct
    (A B C : Submodule ℝ (Form 1)) : Submodule ℝ (Form 3) :=
  submoduleProduct A (submoduleProduct B C)

private theorem pairProduct_le_cofactor_of_left_kernel
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    {H : Submodule ℝ (Form 2)}
    (hH : H = LinearMap.ker F.left) :
    submoduleProduct (LinearMap.ker P.linear)
      (⊤ : Submodule ℝ (Form 1)) ≤ H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xy, rfl⟩
  exact product_mem_cofactorSpan_of_purePower F P hH xy.1.2

private theorem pairProduct_le_cofactor_of_right_kernel
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    {H : Submodule ℝ (Form 2)}
    (hH : H = LinearMap.ker F.left) :
    submoduleProduct (⊤ : Submodule ℝ (Form 1))
      (LinearMap.ker P.linear) ≤ H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xy, rfl⟩
  have hmem := product_mem_cofactorSpan_of_purePower
    F P hH (x := (xy.2 : Form 1)) (y := (xy.1 : Form 1)) xy.2.2
  have heq : formMul (xy.1 : Form 1) (xy.2 : Form 1) =
      formMul (xy.2 : Form 1) (xy.1 : Form 1) := by
    apply Subtype.ext
    exact formMul_comm (xy.1 : Form 1) (xy.2 : Form 1)
  change formMul (xy.1 : Form 1) (xy.2 : Form 1) ∈ H
  rw [heq]
  exact hmem

private theorem tripleProduct_le_fixedFactor_outer
    (E : Submodule ℝ (Form 1))
    {A C : Submodule ℝ (Form 1)} {H : Submodule ℝ (Form 2)}
    (hAC : submoduleProduct A C ≤ H) :
    tripleProduct E A C ≤ submoduleProduct E H := by
  exact submoduleProduct_mono le_rfl hAC

private theorem tripleProduct_le_fixedFactor_middle
    (E : Submodule ℝ (Form 1))
    {A C : Submodule ℝ (Form 1)} {H : Submodule ℝ (Form 2)}
    (hAC : submoduleProduct A C ≤ H) :
    tripleProduct A E C ≤ submoduleProduct E H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct E C ≤
      (submoduleProduct E H).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have hpair : formMul (xq.1 : Form 1) (yz.2 : Form 1) ∈ H :=
      hAC (formMul_mem_submoduleProduct xq.1.2 yz.2.2)
    have htarget : formMul (yz.1 : Form 1)
        (formMul (xq.1 : Form 1) (yz.2 : Form 1)) ∈
        submoduleProduct E H :=
      formMul_mem_submoduleProduct yz.1.2 hpair
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        submoduleProduct E H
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

private theorem tripleProduct_le_fixedFactor_right
    (E : Submodule ℝ (Form 1))
    {A C : Submodule ℝ (Form 1)} {H : Submodule ℝ (Form 2)}
    (hAC : submoduleProduct A C ≤ H) :
    tripleProduct A C E ≤ submoduleProduct E H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct C E ≤
      (submoduleProduct E H).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have hpair : formMul (xq.1 : Form 1) (yz.1 : Form 1) ∈ H :=
      hAC (formMul_mem_submoduleProduct xq.1.2 yz.1.2)
    have htarget : formMul (yz.2 : Form 1)
        (formMul (xq.1 : Form 1) (yz.1 : Form 1)) ∈
        submoduleProduct E H :=
      formMul_mem_submoduleProduct yz.2.2 hpair
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        submoduleProduct E H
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

private theorem split_tripleProduct_le
    (E W T : Submodule ℝ (Form 1))
    (U : Submodule ℝ (Form 3))
    (hEEE : tripleProduct E E E ≤ U)
    (hEEW : tripleProduct E E W ≤ U)
    (hEWE : tripleProduct E W E ≤ U)
    (hEWW : tripleProduct E W W ≤ U)
    (hWEE : tripleProduct W E E ≤ U)
    (hWEW : tripleProduct W E W ≤ U)
    (hWWE : tripleProduct W W E ≤ U)
    (hWWW : tripleProduct W W W ≤ U)
    (hT : T = E ⊔ W) :
    tripleProduct T T T ≤ U := by
  subst T
  simp only [tripleProduct, submoduleProduct_sup_left,
    submoduleProduct_sup_right]
  exact sup_le
    (sup_le
      (sup_le hEEE hWEE)
      (sup_le hEWE hWWE))
    (sup_le
      (sup_le hEEW hWEW)
      (sup_le hEWW hWWW))

private theorem tripleProduct_top_eq_top :
    tripleProduct (⊤ : Submodule ℝ (Form 1)) ⊤ ⊤ =
      (⊤ : Submodule ℝ (Form 3)) := by
  unfold tripleProduct
  rw [submoduleProduct_top_linears_eq_top,
    submoduleProduct_top_linear_quadratic_eq_top]

def pureCube (ell : Form 1) : Form 3 :=
  formMul ell (formMul ell ell)

private theorem tripleProduct_span_singleton_eq_pureCube
    (ell : Form 1) :
    tripleProduct (ℝ ∙ ell) (ℝ ∙ ell) (ℝ ∙ ell) =
      ℝ ∙ pureCube ell := by
  unfold tripleProduct pureCube
  rw [submoduleProduct_span_singleton,
    submoduleProduct_span_singleton]

/-- Transverse rank-one normal form, expressed without coordinates: modulo
the common-factor cubic space, every cubic is a pure cube plus a cubic in the
two-dimensional kernel of the rank-one functional. -/
theorem exists_transverse_cubic_decomposition
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    (ell : Form 1) (hdell : P.linear ell ≠ 0)
    (H : Submodule ℝ (Form 2))
    (hH : H = LinearMap.ker F.left)
    (q : Form 3) :
    ∃ (c : ℝ) (k g : Form 3),
      k ∈ commonFactorCubicSpace ell H ∧
      g ∈ binaryCubics (LinearMap.ker P.linear) ∧
      q = c • pureCube ell + k + g := by
  classical
  let E : Submodule ℝ (Form 1) := ℝ ∙ ell
  let W : Submodule ℝ (Form 1) := LinearMap.ker P.linear
  let L : Submodule ℝ (Form 3) := commonFactorCubicSpace ell H
  let C : Submodule ℝ (Form 3) := ℝ ∙ pureCube ell
  let G : Submodule ℝ (Form 3) := binaryCubics W
  let T : Submodule ℝ (Form 3) := (C ⊔ L) ⊔ G
  have hsplit : E ⊔ W = ⊤ := by
    rw [sup_comm]
    exact ker_sup_span_eq_top_of_apply_ne_zero P.linear ell hdell
  have hleft := pairProduct_le_cofactor_of_left_kernel F P hH
  have hright := pairProduct_le_cofactor_of_right_kernel F P hH
  have hEW : submoduleProduct E W ≤ H := by
    exact (submoduleProduct_mono (show E ≤ ⊤ from le_top) le_rfl).trans hright
  have hWE : submoduleProduct W E ≤ H := by
    exact (submoduleProduct_mono le_rfl (show E ≤ ⊤ from le_top)).trans hleft
  have hWW : submoduleProduct W W ≤ H := by
    exact (submoduleProduct_mono le_rfl (show W ≤ ⊤ from le_top)).trans hleft
  have hCle : C ≤ T := le_sup_left.trans le_sup_left
  have hLle : L ≤ T := le_sup_right.trans le_sup_left
  have hGle : G ≤ T := le_sup_right
  have hEEE : tripleProduct E E E ≤ T := by
    rw [show tripleProduct E E E = C by
      simp [E, C, tripleProduct_span_singleton_eq_pureCube]]
    exact hCle
  have hEEW : tripleProduct E E W ≤ T :=
    (tripleProduct_le_fixedFactor_outer E hEW).trans hLle
  have hEWE : tripleProduct E W E ≤ T :=
    (tripleProduct_le_fixedFactor_outer E hWE).trans hLle
  have hEWW : tripleProduct E W W ≤ T :=
    (tripleProduct_le_fixedFactor_outer E hWW).trans hLle
  have hWEE : tripleProduct W E E ≤ T :=
    (tripleProduct_le_fixedFactor_middle E hWE).trans hLle
  have hWEW : tripleProduct W E W ≤ T :=
    (tripleProduct_le_fixedFactor_middle E hWW).trans hLle
  have hWWE : tripleProduct W W E ≤ T :=
    (tripleProduct_le_fixedFactor_right E hWW).trans hLle
  have hWWW : tripleProduct W W W ≤ T := by
    change binaryCubics W ≤ T
    exact hGle
  have htopLe : (⊤ : Submodule ℝ (Form 3)) ≤ T := by
    rw [← tripleProduct_top_eq_top]
    exact split_tripleProduct_le E W ⊤ T
      hEEE hEEW hEWE hEWW hWEE hWEW hWWE hWWW hsplit.symm
  have hTtop : T = ⊤ := top_unique htopLe
  have hqT : q ∈ T := by rw [hTtop]; simp
  rcases Submodule.mem_sup.mp hqT with ⟨cl, hcl, g, hg, hclg⟩
  rcases Submodule.mem_sup.mp hcl with ⟨cc, hcc, k, hk, hcck⟩
  rcases Submodule.mem_span_singleton.mp hcc with ⟨c, hc⟩
  refine ⟨c, k, g, hk, hg, ?_⟩
  calc
    q = cl + g := hclg.symm
    _ = (cc + k) + g := by rw [hcck]
    _ = c • pureCube ell + k + g := by rw [hc]

private theorem commonFactorCubicSpace_val_mem_spanU
    {u : RankFiveVec} {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    {q : Form 3} (hq : q ∈ commonFactorCubicSpace ell (cofactorSpan h)) :
    q.1 ∈ spanU u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_span_singleton.mp x.1.2 with ⟨r, hr⟩
    have hbase := formMul_cofactor_mem_spanU hu x.2.2
    have heq : formMul (x.1 : Form 1) (x.2 : Form 2) =
        r • formMul ell (x.2 : Form 2) := by
      rw [← hr, formMul_smul_left]
    change (formMul (x.1 : Form 1) (x.2 : Form 2)).1 ∈ spanU u
    rw [heq]
    exact Submodule.smul_mem _ _ hbase
  · simp
  · intro x y _hx _hy hx hy
    simpa using Submodule.add_mem (spanU u) hx hy
  · intro r x _hx hx
    simpa using Submodule.smul_mem (spanU u) r hx

private theorem commonFactorCubicSpace_val_mem_kernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    {q : Form 3} (hq : q ∈ commonFactorCubicSpace ell (cofactorSpan h)) :
    q.1 ∈ catalecticantKernel B p u :=
  spanU_le_catalecticantKernel huAdm hfocp
    (commonFactorCubicSpace_val_mem_spanU huEq hq)

private theorem exists_nonzero_mem_ker_linear_on_forms
    (d : Module.Dual ℝ (Form 1)) (hd : d ≠ 0) :
    ∃ w : Form 1, w ∈ LinearMap.ker d ∧ w ≠ 0 := by
  have hex : ∃ x : Form 1, d x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hd
    ext x
    exact hnone x
  rcases hex with ⟨x₀, hx₀⟩
  have hrange : LinearMap.range d = ⊤ := by
    apply top_unique
    intro r _hr
    refine ⟨(r / d x₀) • x₀, ?_⟩
    rw [map_smul]
    change (r / d x₀) * d x₀ = r
    field_simp [hx₀]
  have hkerDim : Module.finrank ℝ (LinearMap.ker d) = 2 := by
    have hnullity := LinearMap.finrank_range_add_finrank_ker d
    have hrangeDim : Module.finrank ℝ (LinearMap.range d) = 1 := by
      rw [hrange]
      simp
    have hone := finrank_form_one
    omega
  have hkerNe : LinearMap.ker d ≠ ⊥ := by
    intro hbot
    rw [hbot] at hkerDim
    simp at hkerDim
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hkerNe with ⟨w, hw, hwne⟩
  exact ⟨w, hw, hwne⟩

private theorem false_of_hasSyzygyCertificate
    {B : DotForm} {p : Poly} {u : RankFiveVec} {q : Poly}
    (hsocp : IsSOCP B p u) (hq : IsCubic q)
    (hcert : HasSyzygyCertificate B p u q)
    (hneg : B (q ^ 2) (residual p u) < 0) : False := by
  rcases hcert with ⟨iota, hiota, alpha, n, beta, hnK, hid, hbeta⟩
  letI : Fintype iota := hiota
  exact false_of_syzygy_negative_curvature
    (B := B) (p := p) (u := u) (alpha := alpha) (n := n)
    (beta := beta) (q := q) hsocp hnK hq hid hbeta hneg

private theorem hasSyzygyCertificate_pureCube_transverse
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell w : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0) (hwne : w.1 ≠ 0)
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hellwH : formMul ell w ∈ cofactorSpan h)
    (hwwH : formMul w w ∈ cofactorSpan h) :
    HasSyzygyCertificate B p u (pureCube ell).1 := by
  let m : Poly := (formMul ell (formMul ell w)).1
  let s : Poly := (formMul ell (formMul w w)).1
  have hmL : m ∈ spanU u := by
    exact formMul_cofactor_mem_spanU huEq hellwH
  have hmK : m ∈ catalecticantKernel B p u :=
    spanU_le_catalecticantKernel huAdm hfocp hmL
  have hsL : s ∈ spanU u :=
    formMul_cofactor_mem_spanU huEq hwwH
  have hsne : s ≠ 0 := by
    dsimp [s, formMul]
    exact mul_ne_zero hell (mul_ne_zero hwne hwne)
  apply hasSyzygyCertificate_of_product_identity
    (B := B) (p := p) (u := u)
    (iota := Unit) (m := fun _ ↦ m) (n := fun _ ↦ m)
    (s := s) (q := (pureCube ell).1)
  · intro _
    exact hmL
  · intro _
    exact hmK
  · exact hsL
  · exact hsne
  · simp [m, s, pureCube, formMul]
    ring

private theorem hasSyzygyCertificate_binaryCubic_transverse
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell w₀ : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0) (hw₀ne : w₀.1 ≠ 0)
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (H : Submodule ℝ (Form 2)) (hHEq : H = cofactorSpan h)
    (W : Submodule ℝ (Form 1)) (hw₀W : w₀ ∈ W)
    (hTopW : submoduleProduct (⊤ : Submodule ℝ (Form 1)) W ≤ H)
    (hWW : submoduleProduct W W ≤ H)
    {g : Form 3} (hg : g ∈ binaryCubics W) :
    HasSyzygyCertificate B p u g.1 := by
  classical
  rcases (mem_submoduleProduct_iff_exists_finsupp.mp hg) with ⟨c, hc⟩
  let I := c.support
  let ws : I → Form 1 := fun j ↦ c j.1 • (j.1.1 : Form 1)
  let hs : I → Form 2 := fun j ↦ formMul w₀ (ws j)
  let bs : I → Form 2 := fun j ↦ (j.1.2 : Form 2)
  have hwsW : ∀ j, ws j ∈ W := by
    intro j
    exact Submodule.smul_mem W _ j.1.1.2
  have hhsH : ∀ j, hs j ∈ cofactorSpan h := by
    intro j
    rw [← hHEq]
    exact hWW (formMul_mem_submoduleProduct hw₀W (hwsW j))
  have hbsH : ∀ j, bs j ∈ cofactorSpan h := by
    intro j
    rw [← hHEq]
    exact hWW j.1.2.2
  have hellw₀H : formMul ell w₀ ∈ cofactorSpan h := by
    rw [← hHEq]
    exact hTopW (formMul_mem_submoduleProduct (by simp) hw₀W)
  have hexp : (∑ j : I, (formMul (hs j) (bs j)).1) = w₀.1 * g.1 := by
    have hsum : (∑ j : I, formMul (hs j) (bs j)) = formMul w₀ g := by
      let term : (W × binaryQuadrics W) → Form 4 := fun x ↦
        formMul (formMul w₀ (c x • (x.1 : Form 1))) (x.2 : Form 2)
      calc
        (∑ j : I, formMul (hs j) (bs j)) =
            ∑ x ∈ c.support, term x := by
          have hatt := Finset.sum_attach c.support term
          simpa [I, hs, bs, ws, term, Finset.univ_eq_attach] using hatt
        _ = formMul w₀
            (c.sum (fun x r ↦ r • formMul (x.1 : Form 1) (x.2 : Form 2))) := by
          unfold Finsupp.sum
          apply Subtype.ext
          simp only [Submodule.coe_sum, formMul_val]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          simp [term, formMul, MvPolynomial.smul_eq_C_mul]
          ring
        _ = formMul w₀ g := by rw [hc]
    simpa [formMul] using congrArg Subtype.val hsum
  apply hasSyzygyCertificate_of_commonFactor_expansion
    (B := B) (p := p) (u := u) (ell := ell) (a := w₀)
    (h := hs) (b := bs) hell hw₀ne
  · intro j
    exact formMul_cofactor_mem_spanU huEq (hhsH j)
  · intro j
    exact spanU_le_catalecticantKernel huAdm hfocp
      (formMul_cofactor_mem_spanU huEq (hbsH j))
  · exact formMul_cofactor_mem_spanU huEq hellw₀H
  · exact hexp

private theorem residual_square_eq_of_sub_mem_catalecticantKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {q q₀ : Poly} (hq₀ : IsCubic q₀)
    (hk : q - q₀ ∈ catalecticantKernel B p u) :
    B (q ^ 2) (residual p u) = B (q₀ ^ 2) (residual p u) := by
  let k : Poly := q - q₀
  have hqEq : q = q₀ + k := by simp [k]
  have hkq₀ : B (k * q₀) (residual p u) = 0 := hk.2 q₀ hq₀
  have hq₀k : B (q₀ * k) (residual p u) = 0 := by
    rw [mul_comm]
    exact hkq₀
  have hkk : B (k * k) (residual p u) = 0 := hk.2 k hk.1
  rw [hqEq]
  have hsquare : (q₀ + k) ^ 2 =
      q₀ ^ 2 + q₀ * k + k * q₀ + k * k := by ring
  rw [hsquare]
  simp [hq₀k, hkq₀, hkk]

private theorem transverse_split_square_energy
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1}
    (F : RankOneLinearMapFactor
      (commonFactorContractionPairing (residualFunctional B p u) ell))
    (P : PurePowerTwoThreeFactor F)
    (c : ℝ) {g : Form 3}
    (hg : g ∈ binaryCubics (LinearMap.ker P.linear)) :
    B (((c • pureCube ell : Form 3) + g).1 ^ 2) (residual p u) =
      c ^ 2 * B ((pureCube ell).1 ^ 2) (residual p u) +
        B (g.1 ^ 2) (residual p u) := by
  have hright : F.right g = 0 :=
    binaryCubics_le_ker_rankOne_right F P hg
  have hcross : B ((pureCube ell).1 * g.1) (residual p u) = 0 := by
    have happ := F.apply_eq (formMul ell ell) g
    rw [hright, mul_zero] at happ
    simpa [commonFactorContractionPairing_apply, pureCube, formMul,
      mul_assoc] using happ
  have hcross' : B (g.1 * (pureCube ell).1) (residual p u) = 0 := by
    rw [mul_comm]
    exact hcross
  have hsquare : (((c • pureCube ell : Form 3) + g).1) ^ 2 =
      c ^ 2 • ((pureCube ell).1 ^ 2) +
      c • ((pureCube ell).1 * g.1) +
      c • (g.1 * (pureCube ell).1) + g.1 ^ 2 := by
    simp [MvPolynomial.smul_eq_C_mul]
    ring
  rw [hsquare]
  simp [hcross, hcross']

/-- In the transverse rank-one case the residual middle catalecticant is
nonnegative on every cubic square.  A negative square would split into either
a negative pure cube or a negative binary cubic; both have explicit syzygy
certificates. -/
theorem residualCatalecticantNonnegative_of_transverse_commonFactor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0)
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u)
    (hsocp : IsSOCP B p u)
    (F : RankOneLinearMapFactor
      (commonFactorContractionPairing (residualFunctional B p u) ell))
    (P : PurePowerTwoThreeFactor F)
    (hdell : P.linear ell ≠ 0) :
    ∀ q : Poly, IsCubic q → 0 ≤ B (q ^ 2) (residual p u) := by
  classical
  intro q hq
  by_contra hnonneg
  have hneg : B (q ^ 2) (residual p u) < 0 := lt_of_not_ge hnonneg
  let H : Submodule ℝ (Form 2) := cofactorSpan h
  let W : Submodule ℝ (Form 1) := LinearMap.ker P.linear
  have hH : H = LinearMap.ker F.left :=
    cofactorSpan_eq_ker_rankOne_left huEq huLI hsocp.1 F
  let q₃ : Form 3 := ⟨q, hq⟩
  rcases exists_transverse_cubic_decomposition
      F P ell hdell H hH q₃ with ⟨c, k, g, hkL, hgW, hdecomp⟩
  let q₀ : Form 3 := (c • pureCube ell : Form 3) + g
  have hkK : k.1 ∈ catalecticantKernel B p u :=
    commonFactorCubicSpace_val_mem_kernel huEq huAdm hsocp.1 hkL
  have hsub : q - q₀.1 ∈ catalecticantKernel B p u := by
    have heq : q - q₀.1 = k.1 := by
      have hv := congrArg Subtype.val hdecomp
      dsimp [q₃, q₀] at hv ⊢
      rw [hv]
      simp
    rw [heq]
    exact hkK
  have hq₀neg : B (q₀.1 ^ 2) (residual p u) < 0 := by
    rw [← residual_square_eq_of_sub_mem_catalecticantKernel q₀.2 hsub]
    exact hneg
  have henergy := transverse_split_square_energy
    (B := B) (p := p) (u := u) F P c hgW
  change B (q₀.1 ^ 2) (residual p u) = _ at henergy
  obtain ⟨w₀, hw₀W, hw₀neForm⟩ :=
    exists_nonzero_mem_ker_linear_on_forms P.linear P.linear_ne_zero
  have hw₀ne : w₀.1 ≠ 0 := by
    intro hz
    exact hw₀neForm (Subtype.ext hz)
  have hTopW : submoduleProduct (⊤ : Submodule ℝ (Form 1)) W ≤ H := by
    simpa [W, H] using pairProduct_le_cofactor_of_right_kernel F P hH
  have hWW : submoduleProduct W W ≤ H := by
    exact (submoduleProduct_mono (show W ≤ ⊤ from le_top) le_rfl).trans hTopW
  by_cases hpureNeg : B ((pureCube ell).1 ^ 2) (residual p u) < 0
  · have hellwH : formMul ell w₀ ∈ cofactorSpan h := by
      exact hTopW (formMul_mem_submoduleProduct (by simp) hw₀W)
    have hwwH : formMul w₀ w₀ ∈ cofactorSpan h := by
      exact hWW (formMul_mem_submoduleProduct hw₀W hw₀W)
    have hcert := hasSyzygyCertificate_pureCube_transverse
      hell hw₀ne huEq huAdm hsocp.1 hellwH hwwH
    exact false_of_hasSyzygyCertificate hsocp (pureCube ell).2 hcert hpureNeg
  · have hpureNonneg : 0 ≤
        B ((pureCube ell).1 ^ 2) (residual p u) := le_of_not_gt hpureNeg
    have hgneg : B (g.1 ^ 2) (residual p u) < 0 := by
      rw [henergy] at hq₀neg
      have hcSq : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    have hcert := hasSyzygyCertificate_binaryCubic_transverse
      hell hw₀ne huEq huAdm hsocp.1 H rfl W hw₀W hTopW hWW hgW
    exact false_of_hasSyzygyCertificate hsocp g.2 hcert hgneg

/-! ### Tangent rank-one normal form -/

private theorem finrank_ker_nonzero_linear_on_forms_eq_two
    (d : Module.Dual ℝ (Form 1)) (hd : d ≠ 0) :
    Module.finrank ℝ (LinearMap.ker d) = 2 := by
  have hex : ∃ x : Form 1, d x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hd
    ext x
    exact hnone x
  rcases hex with ⟨x₀, hx₀⟩
  have hrange : LinearMap.range d = ⊤ := by
    apply top_unique
    intro r _hr
    refine ⟨(r / d x₀) • x₀, ?_⟩
    rw [map_smul]
    change (r / d x₀) * d x₀ = r
    field_simp [hx₀]
  have hnullity := LinearMap.finrank_range_add_finrank_ker d
  have hrangeDim : Module.finrank ℝ (LinearMap.range d) = 1 := by
    rw [hrange]
    simp
  have hone := finrank_form_one
  omega

private theorem span_pair_eq_ker_of_independent
    (d : Module.Dual ℝ (Form 1)) (hd : d ≠ 0)
    (x y : Form 1) (hx : x ≠ 0)
    (hdx : d x = 0) (hdy : d y = 0) (hy : y ∉ ℝ ∙ x) :
    (ℝ ∙ x) ⊔ (ℝ ∙ y) = LinearMap.ker d := by
  let E : Submodule ℝ (Form 1) := ℝ ∙ x
  let Y : Submodule ℝ (Form 1) := ℝ ∙ y
  have hle : E ⊔ Y ≤ LinearMap.ker d := by
    apply sup_le
    · rw [Submodule.span_le]
      intro z hz
      rcases hz with rfl
      exact hdx
    · rw [Submodule.span_le]
      intro z hz
      rcases hz with rfl
      exact hdy
  have hlt : E < E ⊔ Y := by
    apply lt_of_le_of_ne le_sup_left
    intro heq
    apply hy
    change y ∈ E
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have hdimE : Module.finrank ℝ E = 1 := by
    exact finrank_span_singleton hx
  have hdimStrict : Module.finrank ℝ E <
      Module.finrank ℝ (E ⊔ Y : Submodule ℝ (Form 1)) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hdimSupGt : 1 < Module.finrank ℝ
      (E ⊔ Y : Submodule ℝ (Form 1)) := by
    omega
  have hdimKer : Module.finrank ℝ (LinearMap.ker d) = 2 :=
    finrank_ker_nonzero_linear_on_forms_eq_two d hd
  have hdimSupLe := Submodule.finrank_mono hle
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

private theorem tripleProduct_le_product_outer_right
    (A B C : Submodule ℝ (Form 1)) :
    tripleProduct A B C ≤
      submoduleProduct C (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct B C ≤
      (submoduleProduct C (⊤ : Submodule ℝ (Form 2))).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have htarget : formMul (yz.2 : Form 1)
        (formMul (xq.1 : Form 1) (yz.1 : Form 1)) ∈
        submoduleProduct C (⊤ : Submodule ℝ (Form 2)) :=
      formMul_mem_submoduleProduct yz.2.2 (by simp)
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        submoduleProduct C (⊤ : Submodule ℝ (Form 2))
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

private theorem split_three_two_product_le
    (E Y Z : Submodule ℝ (Form 1))
    (H R : Submodule ℝ (Form 2))
    (U : Submodule ℝ (Form 3))
    (hEH : submoduleProduct E H ≤ U)
    (hYH : submoduleProduct Y H ≤ U)
    (hZH : submoduleProduct Z H ≤ U)
    (hER : submoduleProduct E R ≤ U)
    (hYR : submoduleProduct Y R ≤ U)
    (hZR : submoduleProduct Z R ≤ U) :
    submoduleProduct ((E ⊔ Y) ⊔ Z) (H ⊔ R) ≤ U := by
  simp only [submoduleProduct_sup_left, submoduleProduct_sup_right]
  exact sup_le
    (sup_le (sup_le hEH hYH) hZH)
    (sup_le (sup_le hER hYR) hZR)

/-- Tangent rank-one cubic coverage: after subtracting a common-factor cubic,
every cubic is a sum of a multiple of `y` and a multiple of `z`. -/
theorem exists_tangent_cubic_decomposition
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    (ell y z : Form 1)
    (hell : ell ≠ 0)
    (hdell : P.linear ell = 0) (hdy : P.linear y = 0)
    (hdz : P.linear z ≠ 0)
    (hyNotSpan : y ∉ ℝ ∙ ell)
    (H : Submodule ℝ (Form 2))
    (hH : H = LinearMap.ker F.left)
    (q : Form 3) :
    ∃ (k : Form 3) (a b : Form 2),
      k ∈ commonFactorCubicSpace ell H ∧
      q = k + formMul y a + formMul z b := by
  classical
  let E : Submodule ℝ (Form 1) := ℝ ∙ ell
  let Y : Submodule ℝ (Form 1) := ℝ ∙ y
  let Z : Submodule ℝ (Form 1) := ℝ ∙ z
  let R : Submodule ℝ (Form 2) := ℝ ∙ formMul z z
  let L : Submodule ℝ (Form 3) := commonFactorCubicSpace ell H
  let Y₃ : Submodule ℝ (Form 3) :=
    submoduleProduct Y (⊤ : Submodule ℝ (Form 2))
  let Z₃ : Submodule ℝ (Form 3) :=
    submoduleProduct Z (⊤ : Submodule ℝ (Form 2))
  let T : Submodule ℝ (Form 3) := (L ⊔ Y₃) ⊔ Z₃
  have hEY : E ⊔ Y = LinearMap.ker P.linear := by
    exact span_pair_eq_ker_of_independent P.linear P.linear_ne_zero
      ell y hell hdell hdy hyNotSpan
  have hlinear : (E ⊔ Y) ⊔ Z = ⊤ := by
    rw [hEY]
    exact ker_sup_span_eq_top_of_apply_ne_zero P.linear z hdz
  have hleftzz : F.left (formMul z z) ≠ 0 := by
    rw [P.quadratic_apply]
    exact mul_ne_zero (mul_ne_zero P.scale_ne_zero hdz) hdz
  have hquad : H ⊔ R = ⊤ := by
    rw [hH]
    exact ker_sup_span_eq_top_of_apply_ne_zero F.left (formMul z z) hleftzz
  have hLle : L ≤ T := le_sup_left.trans le_sup_left
  have hYle : Y₃ ≤ T := le_sup_right.trans le_sup_left
  have hZle : Z₃ ≤ T := le_sup_right
  have hEH : submoduleProduct E H ≤ T := hLle
  have hYH : submoduleProduct Y H ≤ T :=
    (submoduleProduct_mono le_rfl le_top).trans hYle
  have hZH : submoduleProduct Z H ≤ T :=
    (submoduleProduct_mono le_rfl le_top).trans hZle
  have hER : submoduleProduct E R ≤ T := by
    have hReq : R = submoduleProduct Z Z := by
      simp [R, Z, submoduleProduct_span_singleton]
    rw [hReq]
    exact (tripleProduct_le_product_outer_right E Z Z).trans hZle
  have hYR : submoduleProduct Y R ≤ T := by
    exact (submoduleProduct_mono le_rfl le_top).trans hYle
  have hZR : submoduleProduct Z R ≤ T := by
    exact (submoduleProduct_mono le_rfl le_top).trans hZle
  have htopLe : (⊤ : Submodule ℝ (Form 3)) ≤ T := by
    rw [← submoduleProduct_top_linear_quadratic_eq_top,
      ← hlinear, ← hquad]
    exact split_three_two_product_le E Y Z H R T
      hEH hYH hZH hER hYR hZR
  have hTtop : T = ⊤ := top_unique htopLe
  have hqT : q ∈ T := by rw [hTtop]; simp
  rcases Submodule.mem_sup.mp hqT with ⟨ly, hly, zb, hzb, hlyzb⟩
  rcases Submodule.mem_sup.mp hly with ⟨k, hk, ya, hya, hkya⟩
  have hYrange : Y₃ = LinearMap.range (formMulLeft (b := 2) y) := by
    exact submoduleProduct_span_singleton_top_eq_range y
  have hZrange : Z₃ = LinearMap.range (formMulLeft (b := 2) z) := by
    exact submoduleProduct_span_singleton_top_eq_range z
  rw [hYrange] at hya
  rw [hZrange] at hzb
  rcases hya with ⟨a, rfl⟩
  rcases hzb with ⟨b, rfl⟩
  change k + formMul y a = ly at hkya
  change ly + formMul z b = q at hlyzb
  refine ⟨k, a, b, hk, ?_⟩
  calc
    q = ly + formMul z b := hlyzb.symm
    _ = (k + formMul y a) + formMul z b := by rw [hkya]
    _ = k + formMul y a + formMul z b := rfl

private theorem rankOne_right_formMul_eq_zero
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) (P : PurePowerTwoThreeFactor F)
    {ell : Form 1} (hdell : P.linear ell = 0) (a : Form 2) :
    F.right (formMul ell a) = 0 := by
  let phi : Module.Dual ℝ (Form 2) :=
    F.right.comp (formMulLeft (b := 2) ell)
  have hle : (⊤ : Submodule ℝ (Form 2)) ≤ LinearMap.ker phi := by
    rw [← submoduleProduct_top_linears_eq_top]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    change F.right (formMul ell
      (formMul (xy.1 : Form 1) (xy.2 : Form 1))) = 0
    rw [P.cubic_apply, hdell]
    ring
  have ha : a ∈ LinearMap.ker phi := hle (by simp)
  exact LinearMap.mem_ker.mp ha

private theorem tangent_auxiliary_square_zero
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (F : RankOneLinearMapFactor
      (commonFactorContractionPairing (residualFunctional B p u) ell))
    (P : PurePowerTwoThreeFactor F)
    (hdell : P.linear ell = 0) (a : Form 2) :
    B ((formMul ell a).1 ^ 2) (residual p u) = 0 := by
  have hright : F.right (formMul ell a) = 0 :=
    rankOne_right_formMul_eq_zero F P hdell a
  have happ := F.apply_eq a (formMul ell a)
  rw [hright, mul_zero] at happ
  simpa [commonFactorContractionPairing_apply, formMul, pow_two,
    mul_assoc] using happ

/-- In the tangent rank-one case every negative cubic square produces an
exact three-direction Hessian contradiction.  The two auxiliary directions
are isotropic for the residual pairing, while Gram--Schmidt makes all three
coefficient vectors mutually orthogonal. -/
theorem residualCatalecticantNonnegative_of_tangent_commonFactor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0)
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u)
    (hsocp : IsSOCP B p u)
    (F : RankOneLinearMapFactor
      (commonFactorContractionPairing (residualFunctional B p u) ell))
    (P : PurePowerTwoThreeFactor F)
    (hdell : P.linear ell = 0) :
    ∀ q : Poly, IsCubic q → 0 ≤ B (q ^ 2) (residual p u) := by
  classical
  intro q hq
  by_contra hnonneg
  have hneg : B (q ^ 2) (residual p u) < 0 := lt_of_not_ge hnonneg
  let H : Submodule ℝ (Form 2) := cofactorSpan h
  have hH : H = LinearMap.ker F.left :=
    cofactorSpan_eq_ker_rankOne_left huEq huLI hsocp.1 F
  have hellForm : ell ≠ 0 := by
    intro heq
    apply hell
    exact congrArg Subtype.val heq
  have hmem : ∀ x : Form 1,
      (formMul (formMul ell ell) x).1 ∈ spanU u := by
    intro x
    have hcofactor : formMul ell x ∈ cofactorSpan h := by
      change formMul ell x ∈ H
      rw [hH]
      change F.left (formMul ell x) = 0
      rw [P.quadratic_apply, hdell]
      ring
    have hspan := formMul_cofactor_mem_spanU huEq hcofactor
    simpa [formMul, mul_assoc] using hspan
  let T : Form 1 →ₗ[ℝ] (Fin 5 → ℝ) :=
    tangentCoefficientMap huLI ell hmem
  have hT : Function.Injective T := by
    exact tangentCoefficientMap_injective huLI hell hmem
  rcases exists_tangent_orthogonal_linear_forms
      T hT P.linear P.linear_ne_zero ell hellForm hdell with
    ⟨y, z, hyne, hdy, hdz, hEllY, hEllZ, hYZ⟩
  have hTellne : T ell ≠ 0 := by
    intro hzero
    apply hellForm
    apply hT
    simpa using hzero
  have hyNotSpan : y ∉ ℝ ∙ ell := by
    intro hySpan
    rcases Submodule.mem_span_singleton.mp hySpan with ⟨r, hr⟩
    have hTy : T y = r • T ell := by
      rw [← hr]
      simp
    have hnormPos : 0 < coefficientNormSq (T ell) :=
      coefficientNormSq_pos_of_ne_zero (T ell) hTellne
    have hrzero : r = 0 := by
      rw [hTy, coefficientDot_smul_right, coefficientDot_self] at hEllY
      nlinarith
    apply hyne
    rw [← hr, hrzero, zero_smul]
  let q₃ : Form 3 := ⟨q, hq⟩
  rcases exists_tangent_cubic_decomposition
      F P ell y z hellForm hdell hdy hdz hyNotSpan H hH q₃ with
    ⟨k, a, b, hkL, hdecomp⟩
  let q₀ : Form 3 := formMul y a + formMul z b
  let n₁ : Form 3 := -formMul ell a
  let n₂ : Form 3 := -formMul ell b
  have hkK : k.1 ∈ catalecticantKernel B p u :=
    commonFactorCubicSpace_val_mem_kernel huEq huAdm hsocp.1 hkL
  have hsub : q - q₀.1 ∈ catalecticantKernel B p u := by
    have heq : q - q₀.1 = k.1 := by
      have hv := congrArg Subtype.val hdecomp
      dsimp [q₃, q₀] at hv ⊢
      rw [hv]
      simp
    rw [heq]
    exact hkK
  have hq₀neg : B (q₀.1 ^ 2) (residual p u) < 0 := by
    rw [← residual_square_eq_of_sub_mem_catalecticantKernel q₀.2 hsub]
    exact hneg
  let c₀ : Fin 5 → ℝ := T ell
  let c₁ : Fin 5 → ℝ := T y
  let c₂ : Fin 5 → ℝ := T z
  have hc₀ne : c₀ ≠ 0 := hTellne
  have hrel₀ : relationPoly u c₀ =
      (formMul (formMul ell ell) ell).1 := by
    exact relationPoly_tangentCoefficientMap huLI ell hmem ell
  have hrel₁ : relationPoly u c₁ =
      (formMul (formMul ell ell) y).1 := by
    exact relationPoly_tangentCoefficientMap huLI ell hmem y
  have hrel₂ : relationPoly u c₂ =
      (formMul (formMul ell ell) z).1 := by
    exact relationPoly_tangentCoefficientMap huLI ell hmem z
  have hrelation : relationPoly u c₀ * q₀.1 +
      relationPoly u c₁ * n₁.1 + relationPoly u c₂ * n₂.1 = 0 := by
    rw [hrel₀, hrel₁, hrel₂]
    dsimp [q₀, n₁, n₂]
    change ((ell.1 * ell.1) * ell.1) *
        (y.1 * a.1 + z.1 * b.1) +
      ((ell.1 * ell.1) * y.1) * (-(ell.1 * a.1)) +
      ((ell.1 * ell.1) * z.1) * (-(ell.1 * b.1)) = 0
    ring
  have hn₁zero : B (n₁.1 ^ 2) (residual p u) = 0 := by
    have hz := tangent_auxiliary_square_zero
      (B := B) (p := p) (u := u) F P hdell a
    simpa [n₁] using hz
  have hn₂zero : B (n₂.1 ^ 2) (residual p u) = 0 := by
    have hz := tangent_auxiliary_square_zero
      (B := B) (p := p) (u := u) F P hdell b
    simpa [n₂] using hz
  exact false_of_tangent_relation_certificate hsocp q₀.2 n₁.2 n₂.2
    hc₀ne hEllY hEllZ hYZ hrelation hn₁zero hn₂zero hq₀neg

/-- The complete nonzero rank-one contraction branch.  Hankel symmetry forces
the outer product to be made from powers of a single linear functional, and
the value of that functional on the common factor selects the transverse or
tangent normal form. -/
theorem residualCatalecticantNonnegative_of_rankOne_commonFactor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hell : ell.1 ≠ 0)
    (huEq : ∀ i, u i = (formMul ell (h i)).1)
    (huAdm : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u)
    (hsocp : IsSOCP B p u)
    (hrank : Module.finrank ℝ (LinearMap.range
      (commonFactorContractionPairing
        (residualFunctional B p u) ell)) = 1) :
    ∀ q : Poly, IsCubic q → 0 ≤ B (q ^ 2) (residual p u) := by
  rcases rankOne_linearMap_factor
      (commonFactorContractionPairing
        (residualFunctional B p u) ell) hrank with ⟨F⟩
  have hHankel : IsHankelTwoThree
      (commonFactorContractionPairing
        (residualFunctional B p u) ell) :=
    commonFactorContractionPairing_isHankelTwoThree
      (residualFunctional B p u) ell
  rcases purePowers_of_hankel_two_three_factor F hHankel with ⟨P⟩
  by_cases hdell : P.linear ell = 0
  · exact residualCatalecticantNonnegative_of_tangent_commonFactor
      hell huEq huAdm huLI hsocp F P hdell
  · exact residualCatalecticantNonnegative_of_transverse_commonFactor
      hell huEq huAdm huLI hsocp F P hdell

private theorem relationPolyLin_ker_ne_bot_of_not_linearIndependent_commonFactor
    {u : RankFiveVec} (hu : ¬ LinearIndependent ℝ u) :
    LinearMap.ker (relationPolyLin u) ≠ ⊥ := by
  intro hker
  apply hu
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmap : relationPolyLin u c = 0 := by
    simpa [relationPolyLin, relationPoly] using hc
  have hcKer : c ∈ LinearMap.ker (relationPolyLin u) := hmap
  rw [hker] at hcKer
  have hcZero : c = 0 := by simpa using hcKer
  simp [hcZero]

/-- The common-linear-factor branch of the ternary-sextic landscape theorem,
with no normal-form or classification assumptions left in its statement. -/
theorem commonFactorResolution : HasCommonFactorResolutionTheorem := by
  intro B p u _hsymm hpos hp hu hsocp hfactor
  letI : Fact B.toQuadraticMap.PosDef := ⟨hpos⟩
  by_cases hli : LinearIndependent ℝ u
  · rcases hfactor with ⟨ell, h, hell, huEq⟩
    rcases commonFactorContractionPairing_eq_zero_or_rank_one
        huEq hli hsocp.1 with hzero | hrank
    · apply residual_eq_zero_of_syzygy_certificates_for_negative_squares
        (B := B) hu hp hsocp
      intro q hq _hneg
      exact hasSyzygyCertificate_of_mu_zero_commonFactor
        hell huEq hli hzero hq
    · by_contra hres
      rcases exists_negative_sos_summand_of_nonzero_residual
          (B := B) hu hp hsocp.1 hres with ⟨q, hq, hneg⟩
      have hnonneg :=
        residualCatalecticantNonnegative_of_rankOne_commonFactor
          hell huEq hu hli hsocp hrank q hq
      exact (not_lt_of_ge hnonneg) hneg
  · exact residual_eq_zero_of_relationPolyLin_ker_ne_bot
      (B := B) hu hp hsocp
      (relationPolyLin_ker_ne_bot_of_not_linearIndependent_commonFactor hli)

end TernarySextic
