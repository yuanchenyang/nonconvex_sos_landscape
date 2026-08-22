import TernarySextic.TernarySexticProof.ProjectiveLinearCoordinates
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationNonrealField
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Homogeneous chart over a nonreal residue field

Generic infrastructure for working with tagged real forms inside
`HomPolyK K = MvPolynomial (Fin 3) K` for a field `K` containing `ℝ`,
mostly under the hypothesis `hK : Module.finrank ℝ K = 2`.

## API summary

* `HomPolyK K`, `complexifyHom K : HomPoly →ₐ[ℝ] HomPolyK K`,
  `homogenizeFormLinear d : Form d →ₗ[ℝ] HomPoly`,
  `complexifyForm K : Form d →ₗ[ℝ] HomPolyK K`
  (`complexifyForm_apply`, `complexifyForm_formMul`,
  `complexifyHom_injective`, `complexifyForm_injective`,
  `complexifyForm_isHomogeneous`, `complexifyForm_eq_zero_iff`).
* `real_coords_unique`, `linearIndependent_one_nonreal`, `nonrealBasisOf`,
  `exists_real_coords`, `exists_nonreal_sq_real hK`, `nonrealUnit hK : K`,
  `nonrealUnit_not_mem_range hK`, `nonrealUnit_sq_real hK`,
  `nonrealUnit_ne_zero`, `nonrealBasis hK`,
  real coordinates `realPart hK`, `imagPart hK : K →ₗ[ℝ] ℝ` with
  `realPart_add_imagPart_smul`, `realPart_imagPart_unique`,
  `realPart_algebraMap`, `imagPart_algebraMap`, `realPart_one`,
  `imagPart_one`, `realPart_nonrealUnit`, `imagPart_nonrealUnit`,
  `imagPart_eq_zero_iff`.
* `realConj hK : K →ₐ[ℝ] K` with `realConj_apply`, `realConj_apply_coords`,
  `realConj_nonrealUnit`, `realConj_algebraMap`, `realConj_realConj`,
  `realConj_eq_self_iff`, `realConj_injective`.
* `conjPoly hK : HomPolyK K →ₐ[ℝ] HomPolyK K` with `conjPoly_apply`,
  `coeff_conjPoly`, `conjPoly_complexifyHom`, `conjPoly_conjPoly`,
  `conjPoly_injective`, `conjPoly_smul`, `conjPoly_X`,
  `conjPoly_isHomogeneous`, `conjPoly_eq_self_iff`,
  `imPoly_eq_zero_of_conjPoly_eq_self`.
* Real/imaginary parts `rePoly hK`, `imPoly hK : HomPolyK K →ₗ[ℝ] HomPoly`
  with `coeff_rePoly`, `coeff_imPoly`, `rePoly_add_nonrealUnit_smul_imPoly`,
  `rePoly_complexifyHom`, `imPoly_complexifyHom`, `rePoly_imPoly_unique`,
  `complexifyHom_add_smul_eq_zero_iff`, `exists_unique_realImaginaryParts`.
* `LinearIndependent.complexify hK hf`,
  `finrank_span_complexify_of_linearIndependent`, `finrank_span_complexify`.
* `evalPoint rho₁ : Fin 3 → K`, `evalLinear pt`, `eval_complexifyForm_one`,
  `eval_complexifyForm_two`.
* `eval_conjPoly`.
* `prime_of_isHomogeneous_one`, `dvd_or_dvd_of_linear_dvd_mul`,
  `exists_C_mul_of_linear_dvd_linear`, `isRelPrime_of_not_dvd_linear`,
  `exists_formMul_of_complexifyForm_dvd`. -/

/-- Ternary polynomials with coefficients in `K`. -/
abbrev HomPolyK (K : Type*) [CommRing K] := MvPolynomial (Fin 3) K

section Complexify

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- Coefficientwise extension of scalars from `ℝ` to `K`. -/
def complexifyHom : HomPoly →ₐ[ℝ] HomPolyK K :=
  MvPolynomial.mapAlgHom (Algebra.ofId ℝ K)

theorem complexifyHom_apply (p : HomPoly) :
    complexifyHom K p = MvPolynomial.map (algebraMap ℝ K) p := rfl

@[simp] theorem coeff_complexifyHom (p : HomPoly) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (complexifyHom K p) =
      algebraMap ℝ K (MvPolynomial.coeff m p) := by
  rw [complexifyHom_apply, MvPolynomial.coeff_map]

@[simp] theorem complexifyHom_X (i : Fin 3) :
    complexifyHom K (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [complexifyHom_apply, MvPolynomial.map_X]

theorem complexifyHom_injective : Function.Injective (complexifyHom K) :=
  MvPolynomial.map_injective _ (algebraMap ℝ K).injective

theorem complexifyHom_isHomogeneous {p : HomPoly} {d : ℕ}
    (hp : p.IsHomogeneous d) : (complexifyHom K p).IsHomogeneous d :=
  hp.map _

/-- Homogenization in a fixed degree, packaged as an `ℝ`-linear map. -/
def homogenizeFormLinear (d : ℕ) : Form d →ₗ[ℝ] HomPoly where
  toFun := homogenizeForm
  map_add' := homogenizeForm_add
  map_smul' := by
    intro r f
    rw [homogenizeForm_smul, MvPolynomial.smul_eq_C_mul]
    simp only [RingHom.id_apply]

@[simp] theorem homogenizeFormLinear_apply {d : ℕ} (f : Form d) :
    homogenizeFormLinear d f = homogenizeForm f := rfl

/-- Homogenize a tagged real form and extend scalars to `K`. -/
def complexifyForm {d : ℕ} : Form d →ₗ[ℝ] HomPolyK K :=
  (complexifyHom K).toLinearMap ∘ₗ homogenizeFormLinear d

theorem complexifyForm_apply {d : ℕ} (f : Form d) :
    complexifyForm K f = complexifyHom K (homogenizeForm f) := rfl

theorem complexifyForm_formMul {a b : ℕ} (f : Form a) (g : Form b) :
    complexifyForm K (formMul f g) =
      complexifyForm K f * complexifyForm K g := by
  simp only [complexifyForm_apply, homogenizeForm_formMul, map_mul]

theorem complexifyForm_injective (d : ℕ) :
    Function.Injective (complexifyForm K (d := d)) :=
  (complexifyHom_injective K).comp (homogenizeForm_injective d)

theorem complexifyForm_isHomogeneous {d : ℕ} (f : Form d) :
    (complexifyForm K f).IsHomogeneous d :=
  complexifyHom_isHomogeneous K (homogenizeForm_isHomogeneous f)

@[simp] theorem complexifyForm_eq_zero_iff {d : ℕ} {f : Form d} :
    complexifyForm K f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply complexifyForm_injective K d
    rw [h, map_zero]
  · rintro rfl
    exact map_zero _

@[simp] theorem complexifyForm_taggedStandardLinearBasis (i : Fin 3) :
    complexifyForm K (taggedStandardLinearBasis i) = MvPolynomial.X i := by
  rw [complexifyForm_apply, taggedStandardLinearBasis_apply,
    homogenizeForm_taggedStandardLinearFamily, complexifyHom_X]

end Complexify

section NonrealUnit

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- Real coordinates with respect to `1` and a nonreal element are unique. -/
theorem real_coords_unique {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) {r s r' s' : ℝ}
    (h : algebraMap ℝ K r + s • theta = algebraMap ℝ K r' + s' • theta) :
    r = r' ∧ s = s' := by
  have h' : algebraMap ℝ K (s - s') * theta = algebraMap ℝ K (r' - r) := by
    rw [map_sub, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def]
    linear_combination h
  obtain ⟨h₁, h₂⟩ := real_mul_nonreal_eq_real_forces_zero htheta h'
  constructor <;> linarith

/-- `1` and a nonreal element are linearly independent over `ℝ`. -/
theorem linearIndependent_one_nonreal {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) :
    LinearIndependent ℝ ![(1 : K), theta] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hc
  have h' : algebraMap ℝ K 0 + c 1 • theta = algebraMap ℝ K (-(c 0)) +
      (0 : ℝ) • theta := by
    rw [map_neg, map_zero, zero_add, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one]
    linear_combination hc
  obtain ⟨h₁, h₂⟩ := real_coords_unique htheta h'
  intro i
  fin_cases i
  · simpa using h₁.symm
  · exact h₂

/-- `1` and a nonreal element form a basis of a two-dimensional real
field. -/
def nonrealBasisOf (hK : Module.finrank ℝ K = 2) {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) :
    Module.Basis (Fin 2) ℝ K :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_one_nonreal htheta) (by rw [Fintype.card_fin, hK])

theorem nonrealBasisOf_apply (hK : Module.finrank ℝ K = 2) {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) (i : Fin 2) :
    nonrealBasisOf hK htheta i = ![(1 : K), theta] i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_one_nonreal htheta) (by rw [Fintype.card_fin, hK])) i

theorem nonrealBasisOf_sum_repr (hK : Module.finrank ℝ K = 2) {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) (z : K) :
    z = algebraMap ℝ K ((nonrealBasisOf hK htheta).repr z 0) +
      (nonrealBasisOf hK htheta).repr z 1 • theta := by
  conv_lhs => rw [← (nonrealBasisOf hK htheta).sum_repr z]
  simp [Fin.sum_univ_two, nonrealBasisOf_apply, Algebra.algebraMap_eq_smul_one]

/-- In a two-dimensional real field every element has real coordinates
with respect to `1` and any nonreal element. -/
theorem exists_real_coords (hK : Module.finrank ℝ K = 2) {theta : K}
    (htheta : theta ∉ Set.range (algebraMap ℝ K)) (z : K) :
    ∃ r s : ℝ, z = algebraMap ℝ K r + s • theta :=
  ⟨_, _, nonrealBasisOf_sum_repr hK htheta z⟩

variable [FiniteDimensional ℝ K]

/-- A two-dimensional real field contains a nonreal element whose square
is real. -/
theorem exists_nonreal_sq_real (hK : Module.finrank ℝ K = 2) :
    ∃ theta : K, theta ∉ Set.range (algebraMap ℝ K) ∧
      ∃ t : ℝ, theta ^ 2 = algebraMap ℝ K t := by
  obtain ⟨θ₀, hθ₀⟩ := exists_not_mem_range_algebraMap_of_finrank_eq_two hK
  obtain ⟨r, s, hrs⟩ := exists_real_coords hK hθ₀ (θ₀ ^ 2)
  refine ⟨θ₀ - algebraMap ℝ K (s / 2), ?_, r + (s / 2) ^ 2, ?_⟩
  · rintro ⟨a, ha⟩
    apply hθ₀
    refine ⟨a + s / 2, ?_⟩
    rw [map_add, ha]
    ring
  · rw [Algebra.smul_def] at hrs
    have hs : algebraMap ℝ K s = algebraMap ℝ K (s / 2) * 2 := by
      rw [← map_ofNat (algebraMap ℝ K) 2, ← map_mul]
      congr 1
      ring
    simp only [map_add, map_pow]
    linear_combination hrs + θ₀ * hs

/-- A chosen nonreal element with real square. -/
def nonrealUnit (hK : Module.finrank ℝ K = 2) : K :=
  Classical.choose (exists_nonreal_sq_real hK)

theorem nonrealUnit_not_mem_range (hK : Module.finrank ℝ K = 2) :
    nonrealUnit hK ∉ Set.range (algebraMap ℝ K) :=
  (Classical.choose_spec (exists_nonreal_sq_real hK)).1

theorem nonrealUnit_sq_real (hK : Module.finrank ℝ K = 2) :
    ∃ t : ℝ, nonrealUnit hK ^ 2 = algebraMap ℝ K t :=
  (Classical.choose_spec (exists_nonreal_sq_real hK)).2

theorem nonrealUnit_ne_zero (hK : Module.finrank ℝ K = 2) :
    nonrealUnit hK ≠ 0 := by
  intro h
  apply nonrealUnit_not_mem_range hK
  exact ⟨0, by rw [map_zero, h]⟩

/-- The basis `1, nonrealUnit hK` of `K`. -/
def nonrealBasis (hK : Module.finrank ℝ K = 2) : Module.Basis (Fin 2) ℝ K :=
  nonrealBasisOf hK (nonrealUnit_not_mem_range hK)

/-- The real coordinate of `z` with respect to `1, nonrealUnit hK`. -/
def realPart (hK : Module.finrank ℝ K = 2) : K →ₗ[ℝ] ℝ :=
  (nonrealBasis hK).coord 0

/-- The imaginary coordinate of `z` with respect to `1, nonrealUnit hK`. -/
def imagPart (hK : Module.finrank ℝ K = 2) : K →ₗ[ℝ] ℝ :=
  (nonrealBasis hK).coord 1

theorem realPart_add_imagPart_smul (hK : Module.finrank ℝ K = 2) (z : K) :
    z = algebraMap ℝ K (realPart hK z) + imagPart hK z • nonrealUnit hK :=
  nonrealBasisOf_sum_repr hK (nonrealUnit_not_mem_range hK) z

theorem realPart_imagPart_unique (hK : Module.finrank ℝ K = 2) {z : K}
    {r s : ℝ} (h : z = algebraMap ℝ K r + s • nonrealUnit hK) :
    realPart hK z = r ∧ imagPart hK z = s :=
  real_coords_unique (nonrealUnit_not_mem_range hK)
    ((realPart_add_imagPart_smul hK z).symm.trans h)

@[simp] theorem realPart_algebraMap (hK : Module.finrank ℝ K = 2) (r : ℝ) :
    realPart hK (algebraMap ℝ K r) = r :=
  (realPart_imagPart_unique hK (r := r) (s := 0) (by simp)).1

@[simp] theorem imagPart_algebraMap (hK : Module.finrank ℝ K = 2) (r : ℝ) :
    imagPart hK (algebraMap ℝ K r) = 0 :=
  (realPart_imagPart_unique hK (r := r) (s := 0) (by simp)).2

@[simp] theorem realPart_one (hK : Module.finrank ℝ K = 2) :
    realPart hK 1 = 1 := by
  rw [← map_one (algebraMap ℝ K), realPart_algebraMap]

@[simp] theorem imagPart_one (hK : Module.finrank ℝ K = 2) :
    imagPart hK 1 = 0 := by
  rw [← map_one (algebraMap ℝ K), imagPart_algebraMap]

@[simp] theorem realPart_nonrealUnit (hK : Module.finrank ℝ K = 2) :
    realPart hK (nonrealUnit hK) = 0 :=
  (realPart_imagPart_unique hK (r := 0) (s := 1) (by simp)).1

@[simp] theorem imagPart_nonrealUnit (hK : Module.finrank ℝ K = 2) :
    imagPart hK (nonrealUnit hK) = 1 :=
  (realPart_imagPart_unique hK (r := 0) (s := 1) (by simp)).2

theorem imagPart_eq_zero_iff (hK : Module.finrank ℝ K = 2) {z : K} :
    imagPart hK z = 0 ↔ z ∈ Set.range (algebraMap ℝ K) := by
  constructor
  · intro h
    refine ⟨realPart hK z, ?_⟩
    conv_rhs => rw [realPart_add_imagPart_smul hK z]
    rw [h, zero_smul, add_zero]
  · rintro ⟨r, rfl⟩
    exact imagPart_algebraMap hK r

end NonrealUnit

section RealConj

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

private theorem conj_mul_aux (hK : Module.finrank ℝ K = 2) (z w : K) :
    algebraMap ℝ K (realPart hK (z * w)) -
        imagPart hK (z * w) • nonrealUnit hK =
      (algebraMap ℝ K (realPart hK z) - imagPart hK z • nonrealUnit hK) *
        (algebraMap ℝ K (realPart hK w) -
          imagPart hK w • nonrealUnit hK) := by
  obtain ⟨t, ht⟩ := nonrealUnit_sq_real hK
  have hz := realPart_add_imagPart_smul hK z
  have hw := realPart_add_imagPart_smul hK w
  set θ := nonrealUnit hK
  set rz := realPart hK z
  set sz := imagPart hK z
  set rw := realPart hK w
  set sw := imagPart hK w
  have hzw : z * w = algebraMap ℝ K (rz * rw + sz * sw * t) +
      (rz * sw + sz * rw) • θ := by
    rw [hz, hw]
    simp only [Algebra.smul_def, map_add, map_mul]
    linear_combination algebraMap ℝ K sz * algebraMap ℝ K sw * ht
  obtain ⟨h₁, h₂⟩ := realPart_imagPart_unique hK hzw
  rw [h₁, h₂]
  simp only [Algebra.smul_def, map_add, map_mul]
  linear_combination (-(algebraMap ℝ K sz * algebraMap ℝ K sw)) * ht

/-- The nontrivial real automorphism of a two-dimensional real field. -/
def realConj (hK : Module.finrank ℝ K = 2) : K →ₐ[ℝ] K :=
  AlgHom.ofLinearMap
    ((Algebra.linearMap ℝ K) ∘ₗ realPart hK -
      (LinearMap.smulRight (imagPart hK) (nonrealUnit hK)))
    (by simp)
    (by
      intro z w
      simp only [LinearMap.sub_apply, LinearMap.comp_apply,
        Algebra.linearMap_apply, LinearMap.smulRight_apply]
      exact conj_mul_aux hK z w)

theorem realConj_apply (hK : Module.finrank ℝ K = 2) (z : K) :
    realConj hK z =
      algebraMap ℝ K (realPart hK z) - imagPart hK z • nonrealUnit hK := rfl

@[simp] theorem realConj_nonrealUnit (hK : Module.finrank ℝ K = 2) :
    realConj hK (nonrealUnit hK) = -nonrealUnit hK := by
  rw [realConj_apply]
  simp

@[simp] theorem realConj_algebraMap (hK : Module.finrank ℝ K = 2) (r : ℝ) :
    realConj hK (algebraMap ℝ K r) = algebraMap ℝ K r :=
  (realConj hK).commutes r

theorem realConj_apply_coords (hK : Module.finrank ℝ K = 2) (r s : ℝ) :
    realConj hK (algebraMap ℝ K r + s • nonrealUnit hK) =
      algebraMap ℝ K r - s • nonrealUnit hK := by
  rw [map_add, realConj_algebraMap, map_smul, realConj_nonrealUnit,
    smul_neg, sub_eq_add_neg]

@[simp] theorem realConj_realConj (hK : Module.finrank ℝ K = 2) (z : K) :
    realConj hK (realConj hK z) = z := by
  conv_rhs => rw [realPart_add_imagPart_smul hK z]
  rw [realConj_apply hK z, sub_eq_add_neg, ← neg_smul, realConj_apply_coords,
    neg_smul, sub_neg_eq_add]

theorem realConj_injective (hK : Module.finrank ℝ K = 2) :
    Function.Injective (realConj hK) :=
  Function.LeftInverse.injective (realConj_realConj hK)

theorem realConj_eq_self_iff (hK : Module.finrank ℝ K = 2) {z : K} :
    realConj hK z = z ↔ z ∈ Set.range (algebraMap ℝ K) := by
  rw [← imagPart_eq_zero_iff hK]
  constructor
  · intro h
    have h' := (realPart_add_imagPart_smul hK z).symm.trans
      (h.symm.trans (realConj_apply hK z))
    rw [sub_eq_add_neg, ← neg_smul] at h'
    have := (real_coords_unique (nonrealUnit_not_mem_range hK) h').2
    linarith
  · intro h
    rw [realConj_apply, h, zero_smul, sub_zero]
    conv_rhs => rw [realPart_add_imagPart_smul hK z, h, zero_smul, add_zero]

end RealConj

section ConjPoly

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- Coefficientwise conjugation on ternary polynomials over `K`. -/
def conjPoly (hK : Module.finrank ℝ K = 2) : HomPolyK K →ₐ[ℝ] HomPolyK K :=
  MvPolynomial.mapAlgHom (realConj hK)

theorem conjPoly_apply (hK : Module.finrank ℝ K = 2) (p : HomPolyK K) :
    conjPoly hK p = MvPolynomial.map (realConj hK : K →+* K) p := rfl

@[simp] theorem coeff_conjPoly (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (conjPoly hK p) =
      realConj hK (MvPolynomial.coeff m p) := by
  rw [conjPoly_apply, MvPolynomial.coeff_map]
  rfl

@[simp] theorem conjPoly_complexifyHom (hK : Module.finrank ℝ K = 2)
    (p : HomPoly) : conjPoly hK (complexifyHom K p) = complexifyHom K p := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_conjPoly, coeff_complexifyHom, realConj_algebraMap]

@[simp] theorem conjPoly_conjPoly (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) : conjPoly hK (conjPoly hK p) = p := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_conjPoly, coeff_conjPoly, realConj_realConj]

theorem conjPoly_injective (hK : Module.finrank ℝ K = 2) :
    Function.Injective (conjPoly hK) :=
  Function.LeftInverse.injective (conjPoly_conjPoly hK)

theorem conjPoly_smul (hK : Module.finrank ℝ K = 2) (c : K) (p : HomPolyK K) :
    conjPoly hK (c • p) = realConj hK c • conjPoly hK p := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_conjPoly, MvPolynomial.coeff_smul, smul_eq_mul, map_mul]

@[simp] theorem conjPoly_X (hK : Module.finrank ℝ K = 2) (i : Fin 3) :
    conjPoly hK (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [conjPoly_apply, MvPolynomial.map_X]

theorem conjPoly_isHomogeneous (hK : Module.finrank ℝ K = 2)
    {p : HomPolyK K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (conjPoly hK p).IsHomogeneous d :=
  hp.map _

/-- The real part of a polynomial over `K`, coefficientwise. -/
def rePoly (hK : Module.finrank ℝ K = 2) : HomPolyK K →ₗ[ℝ] HomPoly :=
  Finsupp.mapRange.linearMap (realPart hK)

/-- The imaginary part of a polynomial over `K`, coefficientwise. -/
def imPoly (hK : Module.finrank ℝ K = 2) : HomPolyK K →ₗ[ℝ] HomPoly :=
  Finsupp.mapRange.linearMap (imagPart hK)

@[simp] theorem coeff_rePoly (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (rePoly hK p) = realPart hK (MvPolynomial.coeff m p) :=
  rfl

@[simp] theorem coeff_imPoly (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (imPoly hK p) = imagPart hK (MvPolynomial.coeff m p) :=
  rfl

/-- Every polynomial over `K` splits into real and imaginary parts. -/
theorem rePoly_add_nonrealUnit_smul_imPoly (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) :
    p = complexifyHom K (rePoly hK p) +
      nonrealUnit hK • complexifyHom K (imPoly hK p) := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, coeff_complexifyHom,
    coeff_complexifyHom, coeff_rePoly, coeff_imPoly, smul_eq_mul, mul_comm,
    ← Algebra.smul_def]
  exact realPart_add_imagPart_smul hK _

@[simp] theorem rePoly_complexifyHom (hK : Module.finrank ℝ K = 2)
    (p : HomPoly) : rePoly hK (complexifyHom K p) = p := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_rePoly, coeff_complexifyHom, realPart_algebraMap]

@[simp] theorem imPoly_complexifyHom (hK : Module.finrank ℝ K = 2)
    (p : HomPoly) : imPoly hK (complexifyHom K p) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_imPoly, coeff_complexifyHom, imagPart_algebraMap,
    MvPolynomial.coeff_zero]

theorem complexifyHom_add_smul_eq_zero_iff (hK : Module.finrank ℝ K = 2)
    {a b : HomPoly} :
    complexifyHom K a + nonrealUnit hK • complexifyHom K b = 0 ↔
      a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hcoeff : ∀ m, algebraMap ℝ K (MvPolynomial.coeff m a) +
        MvPolynomial.coeff m b • nonrealUnit hK =
          algebraMap ℝ K 0 + (0 : ℝ) • nonrealUnit hK := by
      intro m
      have := congrArg (MvPolynomial.coeff m) h
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, coeff_complexifyHom,
        coeff_complexifyHom, MvPolynomial.coeff_zero, smul_eq_mul, mul_comm,
        ← Algebra.smul_def] at this
      rw [this, map_zero, zero_smul, add_zero]
    constructor
    · apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_zero]
      exact (real_coords_unique (nonrealUnit_not_mem_range hK) (hcoeff m)).1
    · apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_zero]
      exact (real_coords_unique (nonrealUnit_not_mem_range hK) (hcoeff m)).2
  · rintro ⟨rfl, rfl⟩
    simp

theorem rePoly_imPoly_unique (hK : Module.finrank ℝ K = 2)
    {p : HomPolyK K} {a b : HomPoly}
    (h : p = complexifyHom K a + nonrealUnit hK • complexifyHom K b) :
    rePoly hK p = a ∧ imPoly hK p = b := by
  have hzero : complexifyHom K (rePoly hK p - a) +
      nonrealUnit hK • complexifyHom K (imPoly hK p - b) = 0 := by
    rw [map_sub, map_sub, smul_sub]
    have h₁ := rePoly_add_nonrealUnit_smul_imPoly hK p
    linear_combination h - h₁
  obtain ⟨h₁, h₂⟩ := (complexifyHom_add_smul_eq_zero_iff hK).mp hzero
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

/-- Unique real/imaginary decomposition of a polynomial over `K`. -/
theorem exists_unique_realImaginaryParts (hK : Module.finrank ℝ K = 2)
    (p : HomPolyK K) :
    ∃! q : HomPoly × HomPoly,
      p = complexifyHom K q.1 + nonrealUnit hK • complexifyHom K q.2 := by
  refine ⟨(rePoly hK p, imPoly hK p),
    rePoly_add_nonrealUnit_smul_imPoly hK p, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨h₁, h₂⟩ := rePoly_imPoly_unique hK h
  rw [Prod.mk.injEq]
  exact ⟨h₁.symm, h₂.symm⟩

theorem conjPoly_eq_self_iff (hK : Module.finrank ℝ K = 2) {p : HomPolyK K} :
    conjPoly hK p = p ↔ ∃ p₀ : HomPoly, p = complexifyHom K p₀ := by
  constructor
  · intro h
    refine ⟨rePoly hK p, ?_⟩
    apply MvPolynomial.ext
    intro m
    rw [coeff_complexifyHom, coeff_rePoly]
    have hm : realConj hK (MvPolynomial.coeff m p) = MvPolynomial.coeff m p := by
      rw [← coeff_conjPoly, h]
    obtain ⟨r, hr⟩ := (realConj_eq_self_iff hK).mp hm
    rw [← hr, realPart_algebraMap]
  · rintro ⟨p₀, rfl⟩
    exact conjPoly_complexifyHom hK p₀

theorem imPoly_eq_zero_of_conjPoly_eq_self (hK : Module.finrank ℝ K = 2)
    {p : HomPolyK K} (h : conjPoly hK p = p) : imPoly hK p = 0 := by
  obtain ⟨p₀, rfl⟩ := (conjPoly_eq_self_iff hK).mp h
  exact imPoly_complexifyHom hK p₀

end ConjPoly

section LinearIndependenceTransfer

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

private theorem smul_complexify_split (hK : Module.finrank ℝ K = 2)
    (c : K) (F : HomPolyK K) :
    c • F = algebraMap ℝ K (realPart hK c) • F +
      nonrealUnit hK • (imagPart hK c • F) := by
  have hc := realPart_add_imagPart_smul hK c
  rw [← smul_comm, ← smul_assoc, ← add_smul, ← hc]

/-- Real linear independence transfers to `K`-linear independence after
extension of scalars. -/
theorem LinearIndependent.complexify (hK : Module.finrank ℝ K = 2)
    {ι : Type*} {f : ι → HomPoly} (hf : LinearIndependent ℝ f) :
    LinearIndependent K (fun i ↦ complexifyHom K (f i)) := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hg i hi
  have hsplit : ∑ i ∈ s, g i • complexifyHom K (f i) =
      complexifyHom K (∑ i ∈ s, realPart hK (g i) • f i) +
        nonrealUnit hK • complexifyHom K (∑ i ∈ s, imagPart hK (g i) • f i) := by
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_complexify_split hK, map_smul, map_smul, algebraMap_smul]
  rw [hsplit] at hg
  obtain ⟨h₁, h₂⟩ := (complexifyHom_add_smul_eq_zero_iff hK).mp hg
  have hr := hf s _ h₁ i hi
  have hs := hf s _ h₂ i hi
  rw [realPart_add_imagPart_smul hK (g i), hr, hs, map_zero, zero_smul,
    add_zero]

/-- The `K`-span of a complexified independent family has the expected
dimension. -/
theorem finrank_span_complexify_of_linearIndependent
    (hK : Module.finrank ℝ K = 2) {ι : Type*} [Fintype ι] {f : ι → HomPoly}
    (hf : LinearIndependent ℝ f) :
    Module.finrank K
        (Submodule.span K (Set.range fun i ↦ complexifyHom K (f i))) =
      Fintype.card ι :=
  finrank_span_eq_card (LinearIndependent.complexify hK hf)

/-- The `K`-span of the complexification of a finite-dimensional real
subspace has the same dimension. -/
theorem finrank_span_complexify (hK : Module.finrank ℝ K = 2)
    (V : Submodule ℝ HomPoly) [FiniteDimensional ℝ V] :
    Module.finrank K
        (Submodule.span K (complexifyHom K '' (V : Set HomPoly))) =
      Module.finrank ℝ V := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ V = n := ⟨_, rfl⟩
  let b := Module.finBasisOfFinrankEq ℝ V hn
  let v : Fin n → HomPoly := fun i ↦ (b i : HomPoly)
  have hv : LinearIndependent ℝ v :=
    b.linearIndependent.map' V.subtype V.ker_subtype
  have hspan : V = Submodule.span ℝ (Set.range v) := by
    conv_lhs => rw [← Submodule.map_subtype_top V, ← b.span_eq]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  clear_value v
  let L : HomPoly →ₗ[ℝ] HomPolyK K := (complexifyHom K).toLinearMap
  have himage : complexifyHom K '' (V : Set HomPoly) =
      ((Submodule.span ℝ (Set.range fun i ↦ complexifyHom K (v i)) :
        Submodule ℝ (HomPolyK K)) : Set (HomPolyK K)) := by
    change L '' (V : Set HomPoly) = _
    rw [← Submodule.map_coe, hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [himage, Submodule.span_span_of_tower,
    finrank_span_complexify_of_linearIndependent hK hv, Fintype.card_fin, hn]

end LinearIndependenceTransfer

section EvaluationPoint

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The point of `K³` at which complexified forms evaluate like `rho₁`. -/
def evalPoint (rho₁ : Form 1 →ₗ[ℝ] K) : Fin 3 → K :=
  fun i ↦ rho₁ (taggedStandardLinearBasis i)

/-- Evaluation at a point, as an `ℝ`-linear map. -/
def evalLinear (pt : Fin 3 → K) : HomPolyK K →ₗ[ℝ] K :=
  (MvPolynomial.aeval pt : HomPolyK K →ₐ[K] K).toLinearMap.restrictScalars ℝ

@[simp] theorem evalLinear_apply (pt : Fin 3 → K) (p : HomPolyK K) :
    evalLinear pt p = MvPolynomial.eval pt p := by
  simp [evalLinear]

/-- Linear forms evaluate at `evalPoint rho₁` through `rho₁`. -/
theorem eval_complexifyForm_one (rho₁ : Form 1 →ₗ[ℝ] K) (f : Form 1) :
    MvPolynomial.eval (evalPoint rho₁) (complexifyForm K f) = rho₁ f := by
  have h : evalLinear (evalPoint rho₁) ∘ₗ complexifyForm K = rho₁ := by
    apply taggedStandardLinearBasis.ext
    intro i
    rw [LinearMap.comp_apply, evalLinear_apply,
      complexifyForm_taggedStandardLinearBasis, MvPolynomial.eval_X]
    rfl
  have hf := LinearMap.congr_fun h f
  rw [LinearMap.comp_apply, evalLinear_apply] at hf
  exact hf

/-- Quadratic forms evaluate at `evalPoint rho₁` through a multiplicative
`rho₂`. -/
theorem eval_complexifyForm_two (rho₁ : Form 1 →ₗ[ℝ] K)
    (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (q : Form 2) :
    MvPolynomial.eval (evalPoint rho₁) (complexifyForm K q) = rho₂ q := by
  have hspan : Submodule.span ℝ
      (Set.range fun x : (⊤ : Submodule ℝ (Form 1)) × (⊤ : Submodule ℝ (Form 1)) ↦
        formMul (x.1 : Form 1) (x.2 : Form 1)) = ⊤ :=
    submoduleProduct_top_linears_eq_top
  have h : evalLinear (evalPoint rho₁) ∘ₗ complexifyForm K = rho₂ := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨⟨f, g⟩, rfl⟩
    show MvPolynomial.eval _ (complexifyForm K (formMul (f : Form 1) (g : Form 1))) =
      rho₂ (formMul (f : Form 1) (g : Form 1))
    rw [complexifyForm_formMul, map_mul,
      eval_complexifyForm_one, eval_complexifyForm_one, hmul]
  have hq := LinearMap.congr_fun h q
  rw [LinearMap.comp_apply, evalLinear_apply] at hq
  exact hq

end EvaluationPoint

section ConjugatePoint

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- Evaluating the conjugate polynomial at the conjugate point conjugates
the value. -/
theorem eval_conjPoly (hK : Module.finrank ℝ K = 2) (pt : Fin 3 → K)
    (p : HomPolyK K) :
    MvPolynomial.eval (fun i ↦ realConj hK (pt i)) (conjPoly hK p) =
      realConj hK (MvPolynomial.eval pt p) := by
  rw [conjPoly_apply, MvPolynomial.eval_map]
  change _ = (realConj hK : K →+* K) (MvPolynomial.eval₂ (RingHom.id K) pt p)
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

end ConjugatePoint

section LinearForms

variable {K : Type*} [Field K]

/-- Nonzero homogeneous linear forms are prime. -/
theorem prime_of_isHomogeneous_one {ℓ : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0) : Prime ℓ := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (hℓ.totalDegree hne)
  intro x hx
  obtain ⟨i, hi⟩ := MvPolynomial.exists_coeff_ne_zero hne
  have hxdvd := hx i
  have hxne : x ≠ 0 := by
    intro hxzero
    obtain ⟨y, hy⟩ := hxdvd
    rw [hxzero, zero_mul] at hy
    exact hi hy
  exact isUnit_iff_ne_zero.mpr hxne

theorem dvd_or_dvd_of_linear_dvd_mul {ℓ a b : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0) (h : ℓ ∣ a * b) :
    ℓ ∣ a ∨ ℓ ∣ b :=
  (prime_of_isHomogeneous_one hℓ hne).dvd_or_dvd h

/-- A linear form not dividing another polynomial is relatively prime to
it. -/
theorem isRelPrime_of_not_dvd_linear {ℓ a : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0) (h : ¬ℓ ∣ a) :
    IsRelPrime ℓ a :=
  (prime_of_isHomogeneous_one hℓ hne).irreducible.isRelPrime_iff_not_dvd.mpr h

/-- A linear form divisible by a nonzero linear form is a scalar multiple
of it. -/
theorem exists_C_mul_of_linear_dvd_linear {ℓ ℓ' : HomPolyK K}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0) (hℓ' : ℓ'.IsHomogeneous 1)
    (h : ℓ ∣ ℓ') : ∃ c : K, ℓ' = MvPolynomial.C c * ℓ := by
  obtain ⟨r, hr⟩ := h
  by_cases hzero : ℓ' = 0
  · exact ⟨0, by rw [hzero, map_zero, zero_mul]⟩
  have hrne : r ≠ 0 := by
    rintro rfl
    exact hzero (by rw [hr, mul_zero])
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hne hrne
  rw [← hr, hℓ'.totalDegree hzero, hℓ.totalDegree hne] at hdeg
  have hrdeg : r.totalDegree = 0 := by omega
  refine ⟨r.coeff 0, ?_⟩
  rw [hr, ← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrdeg, mul_comm]

end LinearForms

section RealDescent

variable {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- A real linear form dividing a real cubic over `K` already divides it
over `ℝ`. -/
theorem exists_formMul_of_complexifyForm_dvd (hK : Module.finrank ℝ K = 2)
    {g : Form 1} {c : Form 3}
    (h : complexifyForm K g ∣ complexifyForm K c) :
    ∃ q : Form 2, c = formMul g q := by
  by_cases hg : g = 0
  · refine ⟨0, ?_⟩
    subst hg
    rw [map_zero, zero_dvd_iff, complexifyForm_eq_zero_iff] at h
    subst h
    apply Subtype.ext
    simp
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    rw [hc]
    apply Subtype.ext
    simp
  obtain ⟨r, hr⟩ := h
  have hgne : complexifyForm K g ≠ 0 := by
    rwa [Ne, complexifyForm_eq_zero_iff]
  have hconj : conjPoly hK r = r := by
    have h₁ := congrArg (conjPoly hK) hr
    rw [complexifyForm_apply, complexifyForm_apply, map_mul,
      conjPoly_complexifyHom, conjPoly_complexifyHom,
      ← complexifyForm_apply, ← complexifyForm_apply] at h₁
    rw [hr] at h₁
    exact (mul_left_cancel₀ hgne h₁).symm
  obtain ⟨r₀, rfl⟩ := (conjPoly_eq_self_iff hK).mp hconj
  have hreal : homogenizeForm c = homogenizeForm g * r₀ := by
    apply complexifyHom_injective K
    rw [map_mul]
    exact hr
  have hcne : homogenizeForm c ≠ 0 := by
    intro h₀
    apply hc
    apply homogenizeForm_injective 3
    rw [h₀, homogenizeForm_zero]
  have hHgne : homogenizeForm g ≠ 0 := by
    intro h₀
    apply hg
    apply homogenizeForm_injective 1
    rw [h₀, homogenizeForm_zero]
  have hr₀ne : r₀ ≠ 0 := by
    rintro rfl
    exact hcne (by rw [hreal, mul_zero])
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hHgne hr₀ne
  rw [← hreal, (homogenizeForm_isHomogeneous c).totalDegree hcne,
    (homogenizeForm_isHomogeneous g).totalDegree hHgne] at hdeg
  have hr₀deg : r₀.totalDegree ≤ 2 := by omega
  refine ⟨⟨dehomogenizeHomPoly r₀,
    (totalDegree_dehomogenizeHomPoly_le r₀).trans hr₀deg⟩, ?_⟩
  apply Subtype.ext
  have h₂ := congrArg dehomogenizeHomPoly hreal
  rw [dehomogenize_homogenizeForm, map_mul, dehomogenize_homogenizeForm] at h₂
  exact h₂

end RealDescent

end TernarySextic
