import TernarySextic.TernarySexticProof.CommonFactor44SyzygyData
import TernarySextic.TernarySexticProof.NonrealHomogeneousChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Complexified linear syzygies in the common-factor `(2,2,3)` branch

At a nonreal residue field `K` (`finrank ℝ K = 2`) with linear evaluation
`rho₁ : Form 1 →ₗ[ℝ] K` whose kernel is the line `ℝ ∙ D.g`, we study the
`K`-span `Syzκ` of the complexified honest linear syzygies of the cubics
`D.u`, the coordinatewise evaluation `Eamb` at the point
`pt := evalPoint rho₁`, and the `r`-weighted coefficient sum `Rmap`.
The evaluated syzygy span `evaluatedLinearSyzygySpan rho₁ D.u` is the
image of `Syzκ` under `Eamb`, and its dimension is bounded below by three
once the "hard lemma" (File C2) is available as a hypothesis.

## Definitions consumed by the hard lemma

* `CommonFactor44SyzygyData.Mκ D K : Submodule K (HomPolyK K)` is the
  `K`-span of the complexified quadrics of `D.M`:
  `Submodule.span K (complexifyForm K '' (D.M : Set (Form 2)))`.
* `linearFormsVanishingAt K pt : Submodule K (HomPolyK K)` is the space
  of homogeneous linear forms vanishing at `pt`:
  `homogeneousSubmodule (Fin 3) K 1 ⊓ LinearMap.ker (evalK pt)`.
* `CommonFactor44SyzygyData.LMκ D K rho₁ : Submodule K (HomPolyK K)` is
  the submodule product
  `linearFormsVanishingAt K (evalPoint rho₁) * D.Mκ K`
  (the `K`-span of products `ℓ * m`, `ℓ` linear with `ℓ(pt) = 0`,
  `m ∈ Mκ`).

## Main results

* `CommonFactor44SyzygyData.Syzκ`, `Eamb`, `Rmap`, `K₀`,
  `evaluatedLinearSyzygySpan_eq_map`, `Rmap_mem_span_g`,
  `finrank_S₀_le_finrank_inf_ker_Rmap`, `finrank_K₀_le_one` (N1),
  `exists_obstruction_of_K₀_ne_bot`, `cPrime`, `cPrime_not_dvd`,
  `complexifyForm_cPrime_mem_LMκ` (step 6),
  `exists_mem_Syzκ_Rmap_ne_zero_of_finrank_nine`, and the count
  `three_le_finrank_evaluatedLinearSyzygySpan_of_nonreal_of_hardLemma`. -/

section EvalK

variable (K : Type*) [Field K]

/-- Evaluation at a point of `K³`, as a `K`-linear map. -/
def evalK (pt : Fin 3 → K) : HomPolyK K →ₗ[K] K :=
  (MvPolynomial.aeval pt : HomPolyK K →ₐ[K] K).toLinearMap

@[simp] theorem evalK_apply (pt : Fin 3 → K) (p : HomPolyK K) :
    evalK K pt p = MvPolynomial.eval pt p := by
  simp [evalK]

/-- Homogeneous linear forms vanishing at a point. -/
def linearFormsVanishingAt (pt : Fin 3 → K) : Submodule K (HomPolyK K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K 1 ⊓ LinearMap.ker (evalK K pt)

theorem mem_linearFormsVanishingAt_iff (pt : Fin 3 → K) (ℓ : HomPolyK K) :
    ℓ ∈ linearFormsVanishingAt K pt ↔
      ℓ.IsHomogeneous 1 ∧ MvPolynomial.eval pt ℓ = 0 := by
  rw [linearFormsVanishingAt, Submodule.mem_inf, LinearMap.mem_ker,
    MvPolynomial.mem_homogeneousSubmodule, evalK_apply]

end EvalK


section Transfer

variable {K : Type*} [Field K] [Algebra ℝ K]
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] [Module K W] [IsScalarTower ℝ K W]

/-- A real-linear map into a `K`-module separating real and imaginary
parts. -/
def SplitsNonreal [FiniteDimensional ℝ K] (hK : Module.finrank ℝ K = 2) (φ : V →ₗ[ℝ] W) : Prop :=
  ∀ a b : V, φ a + nonrealUnit hK • φ b = 0 → a = 0 ∧ b = 0

theorem smul_eq_realPart_smul_add [FiniteDimensional ℝ K] (hK : Module.finrank ℝ K = 2) (c : K)
    (w : W) :
    c • w = realPart hK c • w + nonrealUnit hK • (imagPart hK c • w) := by
  conv_lhs => rw [realPart_add_imagPart_smul hK c]
  rw [add_smul, algebraMap_smul, smul_assoc, smul_comm]

/-- Real linear independence transfers along a splitting map. -/
theorem LinearIndependent.of_splitsNonreal [FiniteDimensional ℝ K] (hK : Module.finrank ℝ K = 2)
    {φ : V →ₗ[ℝ] W} (hφ : SplitsNonreal hK φ) {ι : Type*} {f : ι → V}
    (hf : LinearIndependent ℝ f) : LinearIndependent K (fun i ↦ φ (f i)) := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hg i hi
  have hsplit : ∑ i ∈ s, g i • φ (f i) =
      φ (∑ i ∈ s, realPart hK (g i) • f i) +
        nonrealUnit hK • φ (∑ i ∈ s, imagPart hK (g i) • f i) := by
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_realPart_smul_add hK, map_smul, map_smul]
  rw [hsplit] at hg
  obtain ⟨h₁, h₂⟩ := hφ _ _ hg
  have hr := hf s _ h₁ i hi
  have hs := hf s _ h₂ i hi
  rw [realPart_add_imagPart_smul hK (g i), hr, hs, map_zero, zero_smul,
    add_zero]

/-- The `K`-span of the image of a real subspace is spanned by the image
of a basis. -/
theorem span_image_eq_span_range_basis (φ : V →ₗ[ℝ] W)
    (U : Submodule ℝ V) {n : ℕ} (b : Module.Basis (Fin n) ℝ U) :
    Submodule.span K (φ '' (U : Set V)) =
      Submodule.span K (Set.range fun i ↦ φ (b i : V)) := by
  let v : Fin n → V := fun i ↦ (b i : V)
  have hspan : U = Submodule.span ℝ (Set.range v) := by
    conv_lhs => rw [← Submodule.map_subtype_top U, ← b.span_eq]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have himage : φ '' (U : Set V) =
      ((Submodule.span ℝ (Set.range fun i ↦ φ (v i)) :
        Submodule ℝ W) : Set W) := by
    rw [← Submodule.map_coe, hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [himage, Submodule.span_span_of_tower]

theorem finiteDimensional_span_image (φ : V →ₗ[ℝ] W)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    FiniteDimensional K (Submodule.span K (φ '' (U : Set V))) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ U = n := ⟨_, rfl⟩
  rw [span_image_eq_span_range_basis φ U (Module.finBasisOfFinrankEq ℝ U hn)]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

variable [FiniteDimensional ℝ K]

/-- The `K`-span of the image of a finite-dimensional real subspace under
a splitting map has the same dimension. -/
theorem finrank_span_image_of_splitsNonreal (hK : Module.finrank ℝ K = 2)
    {φ : V →ₗ[ℝ] W} (hφ : SplitsNonreal hK φ)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    Module.finrank K (Submodule.span K (φ '' (U : Set V))) =
      Module.finrank ℝ U := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ U = n := ⟨_, rfl⟩
  let b := Module.finBasisOfFinrankEq ℝ U hn
  rw [span_image_eq_span_range_basis φ U b]
  have hv : LinearIndependent ℝ (fun i ↦ (b i : V)) :=
    b.linearIndependent.map' U.subtype U.ker_subtype
  rw [finrank_span_eq_card (LinearIndependent.of_splitsNonreal hK hφ hv),
    Fintype.card_fin, hn]

end Transfer

section ComplexifySplits

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- Coordinatewise complexification of a vector of linear forms. -/
def complexifyVec : (Fin 5 → Form 1) →ₗ[ℝ] (Fin 5 → HomPolyK K) :=
  LinearMap.pi fun i ↦ (complexifyForm K) ∘ₗ LinearMap.proj i

@[simp] theorem complexifyVec_apply (σ : Fin 5 → Form 1) (i : Fin 5) :
    complexifyVec K σ i = complexifyForm K (σ i) := rfl

variable [FiniteDimensional ℝ K]

theorem complexifyForm_splitsNonreal (hK : Module.finrank ℝ K = 2)
    (d : ℕ) : SplitsNonreal hK (complexifyForm K (d := d)) := by
  intro a b hab
  rw [complexifyForm_apply, complexifyForm_apply,
    complexifyHom_add_smul_eq_zero_iff] at hab
  exact ⟨homogenizeForm_injective d (by rw [hab.1, homogenizeForm_zero]),
    homogenizeForm_injective d (by rw [hab.2, homogenizeForm_zero])⟩

theorem complexifyVec_splitsNonreal (hK : Module.finrank ℝ K = 2) :
    SplitsNonreal hK (complexifyVec K) := by
  intro a b hab
  have h : ∀ i, a i = 0 ∧ b i = 0 := by
    intro i
    apply complexifyForm_splitsNonreal K hK 1
    have := congrFun hab i
    simpa using this
  exact ⟨funext fun i ↦ (h i).1, funext fun i ↦ (h i).2⟩

end ComplexifySplits


section FinrankHelpers

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

/-- Rank–nullity for a linear map restricted to a finite-dimensional
submodule, phrased with images and intersections. -/
theorem finrank_map_add_finrank_inf_ker (A : Submodule K V)
    [FiniteDimensional K A] (φ : V →ₗ[K] Y) :
    Module.finrank K (A.map φ) + Module.finrank K ↥(A ⊓ LinearMap.ker φ) =
      Module.finrank K A := by
  have h := (φ.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hcomap : (LinearMap.ker φ).comap A.subtype =
      (A ⊓ LinearMap.ker φ).comap A.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

theorem one_le_finrank_of_mem_ne_zero {A : Submodule K V}
    [FiniteDimensional K A] {x : V} (hx : x ∈ A) (hne : x ≠ 0) :
    1 ≤ Module.finrank K A :=
  Submodule.one_le_finrank_iff.mpr ((A.ne_bot_iff).mpr ⟨x, hx, hne⟩)

end FinrankHelpers


section LinearFormsFinite

variable (K : Type*) [Field K]

instance finiteDimensional_homogeneousSubmodule_one :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin 3) K 1) := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem finrank_homogeneousSubmodule_one :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K 1) = 3 := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,
    finrank_span_eq_card (MvPolynomial.linearIndependent_X (Fin 3) K),
    Fintype.card_fin]

instance finiteDimensional_linearFormsVanishingAt (pt : Fin 3 → K) :
    FiniteDimensional K (linearFormsVanishingAt K pt) :=
  Submodule.finiteDimensional_of_le
    (S₂ := MvPolynomial.homogeneousSubmodule (Fin 3) K 1) inf_le_left

end LinearFormsFinite


section LinearFormsAtPoint

variable (K : Type*) [Field K]

/-- Linear forms vanishing at a nonzero point form a plane. -/
theorem finrank_linearFormsVanishingAt {pt : Fin 3 → K} (hpt : pt ≠ 0) :
    Module.finrank K (linearFormsVanishingAt K pt) = 2 := by
  have h := finrank_map_add_finrank_inf_ker
    (MvPolynomial.homogeneousSubmodule (Fin 3) K 1) (evalK K pt)
  rw [finrank_homogeneousSubmodule_one] at h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hpt
  have htop : (MvPolynomial.homogeneousSubmodule (Fin 3) K 1).map (evalK K pt) =
      ⊤ := by
    apply top_unique
    intro z _
    refine ⟨(z * (pt j)⁻¹) • MvPolynomial.X j, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule,
        MvPolynomial.smul_eq_C_mul]
      exact MvPolynomial.isHomogeneous_C_mul_X _ _
    · rw [evalK_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, mul_assoc, inv_mul_cancel₀ hj, mul_one]
  rw [htop, finrank_top, Module.finrank_self] at h
  change Module.finrank K ↥(MvPolynomial.homogeneousSubmodule (Fin 3) K 1 ⊓
    LinearMap.ker (evalK K pt)) = 2
  omega

/-- A cofactor of a nonzero linear form in a homogeneous product is
homogeneous. -/
theorem isHomogeneous_of_linear_mul {ℓ n : HomPolyK K} {d : ℕ}
    (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0)
    (h : (ℓ * n).IsHomogeneous (1 + d)) : n.IsHomogeneous d := by
  have hdecomp := MvPolynomial.sum_homogeneousComponent n
  have hmul : ℓ * n = ∑ i ∈ Finset.range (n.totalDegree + 1),
      ℓ * MvPolynomial.homogeneousComponent i n := by
    rw [← Finset.mul_sum, hdecomp]
  have h1 : MvPolynomial.homogeneousComponent (1 + d) (ℓ * n) = ℓ * n := by
    rw [MvPolynomial.homogeneousComponent_of_mem h, if_pos rfl]
  have h2 : MvPolynomial.homogeneousComponent (1 + d) (ℓ * n) =
      ∑ i ∈ Finset.range (n.totalDegree + 1),
        if 1 + d = 1 + i then ℓ * MvPolynomial.homogeneousComponent i n else 0 := by
    rw [hmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact MvPolynomial.homogeneousComponent_of_mem
      (hℓ.mul (MvPolynomial.homogeneousComponent_isHomogeneous i n))
  by_cases hd : d ∈ Finset.range (n.totalDegree + 1)
  · have h3 : (∑ i ∈ Finset.range (n.totalDegree + 1),
        if 1 + d = 1 + i then ℓ * MvPolynomial.homogeneousComponent i n else 0) =
          ℓ * MvPolynomial.homogeneousComponent d n := by
      rw [Finset.sum_eq_single d]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg]
        omega
      · intro habs
        exact absurd hd habs
    have heq : ℓ * n = ℓ * MvPolynomial.homogeneousComponent d n := by
      rw [← h1, h2, h3]
    rw [mul_left_cancel₀ hne heq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d n
  · have h3 : (∑ i ∈ Finset.range (n.totalDegree + 1),
        if 1 + d = 1 + i then ℓ * MvPolynomial.homogeneousComponent i n else 0) =
          0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [if_neg]
      intro heq
      apply hd
      have hid : i = d := by omega
      rw [← hid]
      exact hi
    have heq : ℓ * n = 0 := by
      rw [← h1, h2, h3]
    rw [(mul_eq_zero.mp heq).resolve_left hne]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Two linear forms in three variables have a common nonzero zero. -/
theorem exists_common_zero_of_two_linear_forms
    (c : Fin 2 → Fin 3 → K) :
    ∃ P : Fin 3 → K, P ≠ 0 ∧ ∀ j, ∑ k, c j k * P k = 0 := by
  let φ : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    LinearMap.pi fun j ↦ ∑ k, c j k • LinearMap.proj k
  have hφ : ∀ P j, φ P j = ∑ k, c j k * P k := by
    intro P j
    simp [φ]
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    norm_num
  obtain ⟨P, hP, hne⟩ := (LinearMap.ker φ).ne_bot_iff.mp hker
  refine ⟨P, hne, fun j ↦ ?_⟩
  rw [← hφ]
  rw [LinearMap.mem_ker] at hP
  rw [hP]
  rfl

end LinearFormsAtPoint

section EvalPointFacts

variable (K : Type*) [Field K] [Algebra ℝ K]

theorem evalPoint_ne_zero {rho₁ : Form 1 →ₗ[ℝ] K}
    (hrho₁ : Function.Surjective rho₁) : evalPoint rho₁ ≠ 0 := by
  intro hzero
  have hrho : rho₁ = 0 := by
    apply taggedStandardLinearBasis.ext
    intro i
    exact congrFun hzero i
  obtain ⟨f, hf⟩ := hrho₁ 1
  rw [hrho, LinearMap.zero_apply] at hf
  exact zero_ne_one hf

/-- A complexified linear form in standard coordinates. -/
theorem complexifyForm_eq_sum_X (f : Form 1) :
    complexifyForm K f = ∑ k, algebraMap ℝ K (taggedStandardLinearBasis.repr f k) •
      MvPolynomial.X k := by
  conv_lhs => rw [← taggedStandardLinearBasis.sum_repr f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, complexifyForm_taggedStandardLinearBasis, algebraMap_smul]

theorem eval_complexifyForm_eq_sum (f : Form 1) (P : Fin 3 → K) :
    MvPolynomial.eval P (complexifyForm K f) =
      ∑ k, algebraMap ℝ K (taggedStandardLinearBasis.repr f k) * P k := by
  rw [complexifyForm_eq_sum_X, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

end EvalPointFacts

namespace CommonFactor44SyzygyData

variable (D : CommonFactor44SyzygyData)

section Definitions

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The `K`-span of the complexified quadrics of `D.M`. -/
def Mκ : Submodule K (HomPolyK K) :=
  Submodule.span K (complexifyForm K '' (D.M : Set (Form 2)))

/-- Products of linear forms vanishing at `evalPoint rho₁` with elements
of `Mκ`. -/
def LMκ (rho₁ : Form 1 →ₗ[ℝ] K) : Submodule K (HomPolyK K) :=
  linearFormsVanishingAt K (evalPoint rho₁) * D.Mκ K

theorem complexifyForm_mem_Mκ {m : Form 2} (hm : m ∈ D.M) :
    complexifyForm K m ∈ D.Mκ K :=
  Submodule.subset_span ⟨m, hm, rfl⟩

end Definitions


section Syzygies

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The coefficient pairing `s ↦ ∑ i, s i * f i`. -/
def sumMulMap (f : Fin 5 → HomPolyK K) :
    (Fin 5 → HomPolyK K) →ₗ[K] HomPolyK K where
  toFun s := ∑ i, s i * f i
  map_add' := by
    intro s t
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c s
    simp [Finset.smul_sum]

omit [Algebra ℝ K] in
@[simp] theorem sumMulMap_apply (f s : Fin 5 → HomPolyK K) :
    sumMulMap K f s = ∑ i, s i * f i := rfl

/-- The `r`-weighted coefficient sum over `K`. -/
def Rmap : (Fin 5 → HomPolyK K) →ₗ[K] HomPolyK K where
  toFun s := ∑ i, algebraMap ℝ K (D.r i) • s i
  map_add' := by
    intro s t
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c s
    simp [Finset.smul_sum, smul_comm c]

@[simp] theorem Rmap_apply (s : Fin 5 → HomPolyK K) :
    D.Rmap K s = ∑ i, algebraMap ℝ K (D.r i) • s i := rfl

/-- Coordinatewise evaluation at a point. -/
def Eamb (pt : Fin 3 → K) : (Fin 5 → HomPolyK K) →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi fun i ↦ evalK K pt ∘ₗ LinearMap.proj i

omit [Algebra ℝ K] in
@[simp] theorem Eamb_apply (pt : Fin 3 → K) (s : Fin 5 → HomPolyK K)
    (i : Fin 5) : Eamb K pt s i = MvPolynomial.eval pt (s i) := by
  simp [Eamb]

/-- The `K`-span of the complexified honest linear syzygies of `u`. -/
def Syzκ : Submodule K (Fin 5 → HomPolyK K) :=
  Submodule.span K (complexifyVec K ''
    (LinearMap.ker (indexedFormMulMap (b := 1) D.u) : Set (Fin 5 → Form 1)))

theorem complexifyVec_mem_Syzκ {σ : Fin 5 → Form 1}
    (hσ : σ ∈ LinearMap.ker (indexedFormMulMap (b := 1) D.u)) :
    complexifyVec K σ ∈ D.Syzκ K :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩

theorem isHomogeneous_of_mem_Syzκ {s : Fin 5 → HomPolyK K}
    (hs : s ∈ D.Syzκ K) (i : Fin 5) : (s i).IsHomogeneous 1 := by
  have hle : D.Syzκ K ≤ Submodule.pi Set.univ
      (fun _ : Fin 5 ↦ MvPolynomial.homogeneousSubmodule (Fin 3) K 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, _, rfl⟩
    intro i _
    exact complexifyForm_isHomogeneous K (σ i)
  exact hle hs i (Set.mem_univ i)

theorem sumMulMap_u_eq_zero_of_mem_Syzκ {s : Fin 5 → HomPolyK K}
    (hs : s ∈ D.Syzκ K) :
    ∑ i, s i * complexifyForm K (D.u i) = 0 := by
  have hle : D.Syzκ K ≤
      LinearMap.ker (sumMulMap K fun i ↦ complexifyForm K (D.u i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, sumMulMap_apply]
    have h0 : ∑ i, formMul (D.u i) (σ i) = 0 := hσ
    have h := congrArg (complexifyForm K) h0
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [complexifyVec_apply, complexifyForm_formMul, mul_comm]
  have := hle hs
  rwa [LinearMap.mem_ker, sumMulMap_apply] at this

theorem Rmap_complexifyVec (σ : Fin 5 → Form 1) :
    D.Rmap K (complexifyVec K σ) = complexifyForm K (D.rCoefficientMap σ) := by
  rw [Rmap_apply, rCoefficientMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexifyVec_apply, map_smul, algebraMap_smul]

theorem complexifyForm_formMul_one_two (g : Form 1) (w : Form 2) :
    complexifyForm K (d := 3) (formMul g w) =
      complexifyForm K g * complexifyForm K w :=
  complexifyForm_formMul K g w

theorem complexifyForm_u_eq (i : Fin 5) :
    complexifyForm K (D.u i) =
      complexifyForm K D.g * complexifyForm K (D.w i) +
        algebraMap ℝ K (D.r i) • complexifyForm K D.c := by
  rw [D.u_eq i, map_add, map_smul, complexifyForm_formMul_one_two, algebraMap_smul]

/-- The basic relation satisfied by every complexified syzygy. -/
theorem g_mul_sumMulMap_w_add_Rmap_mul_c {s : Fin 5 → HomPolyK K}
    (hs : s ∈ D.Syzκ K) :
    complexifyForm K D.g * (∑ i, s i * complexifyForm K (D.w i)) +
      D.Rmap K s * complexifyForm K D.c = 0 := by
  have h := D.sumMulMap_u_eq_zero_of_mem_Syzκ K hs
  rw [← h, Rmap_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexifyForm_u_eq]
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

instance finiteDimensional_Syzκ : FiniteDimensional K (D.Syzκ K) :=
  finiteDimensional_span_image _ _

/-- The evaluated syzygy span is the image of `Syzκ` under coordinatewise
evaluation. -/
theorem evaluatedLinearSyzygySpan_eq_map (rho₁ : Form 1 →ₗ[ℝ] K) :
    evaluatedLinearSyzygySpan rho₁ D.u =
      (D.Syzκ K).map (Eamb K (evalPoint rho₁)) := by
  rw [evaluatedLinearSyzygySpan, Syzκ, Submodule.map_span, Set.image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, σ.2, ?_⟩
    funext i
    simp only [Eamb_apply, complexifyVec_apply, eval_complexifyForm_one]
    rfl
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨⟨σ, hσ⟩, ?_⟩
    funext i
    simp only [Eamb_apply, complexifyVec_apply, eval_complexifyForm_one]
    rfl

end Syzygies


section RmapBounds

variable (K : Type*) [Field K] [Algebra ℝ K]

theorem complexifyForm_g_ne_zero : complexifyForm K D.g ≠ 0 := by
  rw [Ne, complexifyForm_eq_zero_iff]
  exact D.g_ne_zero

theorem isHomogeneous_Rmap {s : Fin 5 → HomPolyK K}
    (hs : s ∈ D.Syzκ K) : (D.Rmap K s).IsHomogeneous 1 := by
  rw [Rmap_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (D.isHomogeneous_of_mem_Syzκ K hs i).C_mul _

variable [FiniteDimensional ℝ K]

theorem not_g_dvd_c (hK : Module.finrank ℝ K = 2) :
    ¬ complexifyForm K D.g ∣ complexifyForm K D.c := by
  intro h
  obtain ⟨q, hq⟩ := exists_formMul_of_complexifyForm_dvd hK h
  exact D.c_not_dvd q hq

/-- The `r`-weighted sum of a complexified syzygy is a multiple of `g`. -/
theorem Rmap_mem_span_g (hK : Module.finrank ℝ K = 2)
    {s : Fin 5 → HomPolyK K} (hs : s ∈ D.Syzκ K) :
    D.Rmap K s ∈ K ∙ complexifyForm K D.g := by
  have hrel := D.g_mul_sumMulMap_w_add_Rmap_mul_c K hs
  have hdvd : complexifyForm K D.g ∣ D.Rmap K s * complexifyForm K D.c :=
    ⟨-(∑ i, s i * complexifyForm K (D.w i)), by linear_combination hrel⟩
  rcases dvd_or_dvd_of_linear_dvd_mul (complexifyForm_isHomogeneous K D.g)
    (D.complexifyForm_g_ne_zero K) hdvd with h | h
  · obtain ⟨t, ht⟩ := exists_C_mul_of_linear_dvd_linear
      (complexifyForm_isHomogeneous K D.g) (D.complexifyForm_g_ne_zero K)
      (D.isHomogeneous_Rmap K hs) h
    exact Submodule.mem_span_singleton.mpr
      ⟨t, by rw [MvPolynomial.smul_eq_C_mul, ht]⟩
  · exact absurd h (D.not_g_dvd_c K hK)

omit [FiniteDimensional ℝ K] in
theorem sumMulMap_w_eq_of_Rmap_eq {s : Fin 5 → HomPolyK K}
    (hs : s ∈ D.Syzκ K) {t : K}
    (ht : D.Rmap K s = t • complexifyForm K D.g) :
    ∑ i, s i * complexifyForm K (D.w i) = -(t • complexifyForm K D.c) := by
  have hrel := D.g_mul_sumMulMap_w_add_Rmap_mul_c K hs
  rw [ht] at hrel
  have h0 : complexifyForm K D.g *
      ((∑ i, s i * complexifyForm K (D.w i)) + t • complexifyForm K D.c) = 0 := by
    rw [MvPolynomial.smul_eq_C_mul] at hrel ⊢
    linear_combination hrel
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (D.complexifyForm_g_ne_zero K)
  · exact eq_neg_of_add_eq_zero_left h

theorem finrank_map_Rmap_le_one (hK : Module.finrank ℝ K = 2)
    {A : Submodule K (Fin 5 → HomPolyK K)} (hA : A ≤ D.Syzκ K) :
    Module.finrank K (A.map (D.Rmap K)) ≤ 1 := by
  have hle : A.map (D.Rmap K) ≤ K ∙ complexifyForm K D.g := by
    rintro _ ⟨s, hs, rfl⟩
    exact D.Rmap_mem_span_g K hK (hA hs)
  have h := Submodule.finrank_mono hle
  rwa [finrank_span_singleton (D.complexifyForm_g_ne_zero K)] at h

/-- The complexified `S₀` sits inside the syzygies with vanishing
`r`-weighted sum. -/
theorem finrank_S₀_le_finrank_inf_ker_Rmap (hK : Module.finrank ℝ K = 2) :
    Module.finrank ℝ D.S₀ ≤
      Module.finrank K ↥(D.Syzκ K ⊓ LinearMap.ker (D.Rmap K)) := by
  have hle : Submodule.span K (complexifyVec K '' (D.S₀ : Set (Fin 5 → Form 1))) ≤
      D.Syzκ K ⊓ LinearMap.ker (D.Rmap K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨D.complexifyVec_mem_Syzκ K (D.S₀_le_ker hσ), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Rmap_complexifyVec]
    have h : D.rCoefficientMap σ = 0 := ((D.mem_S₀_iff σ).mp hσ).1
    rw [h, map_zero]
  have h := Submodule.finrank_mono hle
  rwa [finrank_span_image_of_splitsNonreal hK (complexifyVec_splitsNonreal K hK)]
    at h

end RmapBounds


section CoefficientVectors

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The `r`-weighted sum of a coefficient vector over `K`. -/
def rκ : (Fin 5 → K) →ₗ[K] K where
  toFun v := ∑ i, v i * algebraMap ℝ K (D.r i)
  map_add' := by
    intro v v'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp [Finset.mul_sum, mul_assoc]

@[simp] theorem rκ_apply (v : Fin 5 → K) :
    D.rκ K v = ∑ i, v i * algebraMap ℝ K (D.r i) := rfl

/-- The combination of the complexified quadrics `w` with coefficients in
`K`. -/
def Qκ : (Fin 5 → K) →ₗ[K] HomPolyK K where
  toFun v := ∑ i, v i • complexifyForm K (D.w i)
  map_add' := by
    intro v v'
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp [Finset.smul_sum, smul_smul]

@[simp] theorem Qκ_apply (v : Fin 5 → K) :
    D.Qκ K v = ∑ i, v i • complexifyForm K (D.w i) := rfl

theorem isHomogeneous_Qκ (v : Fin 5 → K) : (D.Qκ K v).IsHomogeneous 2 := by
  rw [Qκ_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (complexifyForm_isHomogeneous K (D.w i)).C_mul _

theorem Qκ_algebraMap (ρ : Fin 5 → ℝ) :
    D.Qκ K (fun i ↦ algebraMap ℝ K (ρ i)) = complexifyForm K (D.Q ρ) := by
  rw [Qκ_apply, Q_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, algebraMap_smul]

theorem rκ_algebraMap (ρ : Fin 5 → ℝ) :
    D.rκ K (fun i ↦ algebraMap ℝ K (ρ i)) = algebraMap ℝ K (D.rFunctional ρ) := by
  rw [rκ_apply, rFunctional_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]

/-- Combinations of `u` over `K` decompose along `g` and `c`. -/
theorem sum_smul_complexifyForm_u_eq (v : Fin 5 → K) :
    ∑ i, v i • complexifyForm K (D.u i) =
      complexifyForm K D.g * D.Qκ K v + D.rκ K v • complexifyForm K D.c := by
  rw [Qκ_apply, rκ_apply, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexifyForm_u_eq]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul]
  ring

variable [FiniteDimensional ℝ K]

theorem linearIndependent_complexifyForm_u (hK : Module.finrank ℝ K = 2) :
    LinearIndependent K (fun i ↦ complexifyForm K (D.u i)) :=
  LinearIndependent.of_splitsNonreal hK (complexifyForm_splitsNonreal K hK 3)
    D.u_linearIndependent

/-- `Qκ` is injective on the kernel of `rκ`. -/
theorem eq_zero_of_rκ_eq_zero_of_Qκ_eq_zero (hK : Module.finrank ℝ K = 2)
    {v : Fin 5 → K} (hr : D.rκ K v = 0) (hQ : D.Qκ K v = 0) : v = 0 := by
  have hsum : ∑ i, v i • complexifyForm K (D.u i) = 0 := by
    rw [sum_smul_complexifyForm_u_eq, hr, hQ, mul_zero, zero_smul, add_zero]
  have hLI := Fintype.linearIndependent_iff.mp
    (D.linearIndependent_complexifyForm_u K hK)
  funext i
  exact hLI v hsum i

/-- Coefficient vectors with vanishing `r`-weighted sum produce elements
of `Mκ`. -/
theorem Qκ_mem_Mκ_of_rκ_eq_zero (hK : Module.finrank ℝ K = 2)
    {v : Fin 5 → K} (hr : D.rκ K v = 0) : D.Qκ K v ∈ D.Mκ K := by
  set θ := nonrealUnit hK
  have hv : ∀ i, v i = algebraMap ℝ K (realPart hK (v i)) +
      imagPart hK (v i) • θ := fun i ↦ realPart_add_imagPart_smul hK (v i)
  have hsplit : v = (fun i ↦ algebraMap ℝ K (realPart hK (v i))) +
      θ • (fun i ↦ algebraMap ℝ K (imagPart hK (v i))) := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hv i]
    rw [Algebra.smul_def, mul_comm]
  have hreal : D.rFunctional (fun i ↦ realPart hK (v i)) = 0 ∧
      D.rFunctional (fun i ↦ imagPart hK (v i)) = 0 := by
    rw [hsplit, map_add, map_smul, rκ_algebraMap, rκ_algebraMap, smul_eq_mul]
      at hr
    have h' : algebraMap ℝ K (D.rFunctional fun i ↦ realPart hK (v i)) +
        (D.rFunctional fun i ↦ imagPart hK (v i)) • θ =
          algebraMap ℝ K 0 + (0 : ℝ) • θ := by
      rw [map_zero, zero_smul, add_zero, Algebra.smul_def, mul_comm]
      exact hr
    exact real_coords_unique (nonrealUnit_not_mem_range hK) h'
  rw [hsplit, map_add, map_smul, Qκ_algebraMap, Qκ_algebraMap]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · exact D.complexifyForm_mem_Mκ K ⟨_, hreal.1, rfl⟩
  · exact D.complexifyForm_mem_Mκ K ⟨_, hreal.2, rfl⟩

end CoefficientVectors


section ProductMembership

variable (K : Type*) [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- A vector of linear forms from a subspace `L'` with vanishing
`r`-weighted sum pairs with `w` into `L' * Mκ`. -/
theorem sumMulMap_w_mem_mul_Mκ (hK : Module.finrank ℝ K = 2)
    (L' : Submodule K (HomPolyK K)) [FiniteDimensional K L']
    {s : Fin 5 → HomPolyK K} (hsL : ∀ i, s i ∈ L') (hR : D.Rmap K s = 0) :
    ∑ i, s i * complexifyForm K (D.w i) ∈ L' * D.Mκ K := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank K L' = n := ⟨_, rfl⟩
  let b := Module.finBasisOfFinrankEq K L' hn
  have hbLI : LinearIndependent K (fun k ↦ (b k : HomPolyK K)) :=
    b.linearIndependent.map' L'.subtype L'.ker_subtype
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → Fin n → K,
      ∀ i, s i = ∑ k, c i k • (b k : HomPolyK K) := by
    refine ⟨fun i k ↦ b.repr ⟨s i, hsL i⟩ k, fun i ↦ ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨s i, hsL i⟩)
    rw [Submodule.coe_sum] at h
    simpa using h.symm
  have hcoef : ∀ k, D.rκ K (fun i ↦ c i k) = 0 := by
    intro k
    have h0 : ∑ k, (∑ i, algebraMap ℝ K (D.r i) * c i k) • (b k : HomPolyK K) = 0 := by
      rw [← hR, Rmap_apply]
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h := Fintype.linearIndependent_iff.mp hbLI _ h0 k
    rw [rκ_apply]
    simpa [mul_comm] using h
  have hEq : ∑ i, s i * complexifyForm K (D.w i) =
      ∑ k, (b k : HomPolyK K) * D.Qκ K (fun i ↦ c i k) := by
    simp only [Qκ_apply, Finset.mul_sum, hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
  rw [hEq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.mul_mem_mul (b k).2
    (D.Qκ_mem_Mκ_of_rκ_eq_zero K hK (hcoef k))

end ProductMembership


section Transverse

/-- A real coefficient vector with `r`-weighted sum one. -/
def rDual : Fin 5 → ℝ :=
  Pi.single (Classical.choose (Function.ne_iff.mp D.r_ne_zero))
    (D.r (Classical.choose (Function.ne_iff.mp D.r_ne_zero)))⁻¹

theorem rFunctional_rDual : D.rFunctional D.rDual = 1 := by
  have hi : D.r (Classical.choose (Function.ne_iff.mp D.r_ne_zero)) ≠ 0 :=
    Classical.choose_spec (Function.ne_iff.mp D.r_ne_zero)
  rw [rFunctional_apply, rDual, Finset.sum_eq_single
    (Classical.choose (Function.ne_iff.mp D.r_ne_zero))]
  · rw [Pi.single_eq_same, inv_mul_cancel₀ hi]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The transverse real cubic `c + g · w*`. -/
def cPrime : Form 3 := D.c + formMul D.g (D.Q D.rDual)

theorem cPrime_not_dvd (q : Form 2) : D.cPrime ≠ formMul D.g q := by
  intro h
  apply D.c_not_dvd (q - D.Q D.rDual)
  apply Subtype.ext
  have hval := congrArg Subtype.val h
  simp only [cPrime, Submodule.coe_add, formMul_val, Submodule.coe_sub] at hval ⊢
  linear_combination hval

theorem Q_mem_submoduleProduct (ρ : Fin 5 → ℝ) :
    D.Q ρ ∈ submoduleProduct (Submodule.span ℝ (Set.range D.a))
      (⊤ : Submodule ℝ (Form 1)) := by
  rw [Q_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (D.w_mem i)

theorem cPrime_mem_submoduleProduct_a :
    D.cPrime ∈ submoduleProduct (Submodule.span ℝ (Set.range D.a))
      (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.add_mem _ D.c_mem ?_
  have h := formMul_mem_submoduleProduct_quadratic_of_mem_linear
    (D.Q_mem_submoduleProduct D.rDual) D.g
  have hEq : formMul D.g (D.Q D.rDual) = formMul (D.Q D.rDual) D.g :=
    Subtype.ext (formMul_comm _ _)
  rw [hEq]
  exact h

theorem cPrime_mem_product_M_of_finrank_nine
    (h9 : Module.finrank ℝ
      (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) = 9) :
    D.cPrime ∈ submoduleProduct D.M (⊤ : Submodule ℝ (Form 1)) := by
  rw [D.M_product_eq_of_finrank_nine h9]
  exact D.cPrime_mem_submoduleProduct_a

/-- When `M · S₁` is nine-dimensional there is a real linear syzygy of `u`
with `r`-weighted sum `-g`. -/
theorem exists_syzygy_rCoefficientMap_eq_neg_g_of_finrank_nine
    (h9 : Module.finrank ℝ
      (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) = 9) :
    ∃ s : Fin 5 → Form 1, s ∈ LinearMap.ker (indexedFormMulMap (b := 1) D.u) ∧
      D.rCoefficientMap s = -D.g := by
  have hmem := D.cPrime_mem_product_M_of_finrank_nine h9
  rw [← D.map_ker_rCoefficientMap_eq] at hmem
  obtain ⟨σ, hσr, hσw⟩ := Submodule.mem_map.mp hmem
  have hσr' : ∑ i, D.r i • σ i = 0 := hσr
  rw [indexedFormMulMap_apply] at hσw
  refine ⟨fun i ↦ σ i - D.rDual i • D.g, ?_, ?_⟩
  · rw [LinearMap.mem_ker, indexedFormMulMap_apply]
    apply Subtype.ext
    have hw := congrArg Subtype.val hσw
    have hr := congrArg Subtype.val hσr'
    have hdual := congrArg (MvPolynomial.C (σ := Fin 2)) D.rFunctional_rDual
    rw [rFunctional_apply, map_sum, map_one] at hdual
    simp only [Submodule.coe_sum, formMul_val, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul, Submodule.coe_zero, cPrime,
      Submodule.coe_add, Q_apply] at hw hr hdual ⊢
    simp only [map_mul] at hdual
    have hterm : ∀ i, (D.u i : Poly) * ((σ i : Poly) - MvPolynomial.C (D.rDual i) * (D.g : Poly)) =
        (D.g : Poly) * ((D.w i : Poly) * (σ i : Poly)) -
          (D.g : Poly) * (D.g : Poly) * (MvPolynomial.C (D.rDual i) * (D.w i : Poly)) +
          (D.c : Poly) * (MvPolynomial.C (D.r i) * (σ i : Poly)) -
          (D.g : Poly) * (D.c : Poly) * (MvPolynomial.C (D.rDual i) * MvPolynomial.C (D.r i)) := by
      intro i
      have hu := congrArg Subtype.val (D.u_eq i)
      simp only [Submodule.coe_add, formMul_val, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul] at hu
      rw [hu]
      ring
    simp only [Submodule.coe_sub, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
      hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw, hr, hdual]
    ring
  · rw [rCoefficientMap_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [hσr']
    have h1 : ∑ i, D.r i * D.rDual i = 1 := by
      rw [← D.rFunctional_rDual, rFunctional_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, one_smul, zero_sub]

end Transverse


section TransverseCubic

variable (K : Type*) [Field K] [Algebra ℝ K]

theorem eval_complexifyForm_g (rho₁ : Form 1 →ₗ[ℝ] K)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    MvPolynomial.eval (evalPoint rho₁) (complexifyForm K D.g) = 0 := by
  rw [eval_complexifyForm_one]
  have h : D.g ∈ LinearMap.ker rho₁ := by
    rw [hgKer]
    exact Submodule.mem_span_singleton_self _
  exact h

theorem complexifyForm_g_mem_linearFormsVanishingAt (rho₁ : Form 1 →ₗ[ℝ] K)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    complexifyForm K D.g ∈ linearFormsVanishingAt K (evalPoint rho₁) :=
  (mem_linearFormsVanishingAt_iff K _ _).mpr
    ⟨complexifyForm_isHomogeneous K D.g, D.eval_complexifyForm_g K rho₁ hgKer⟩

theorem complexifyForm_cPrime_eq :
    complexifyForm K D.cPrime = complexifyForm K D.c +
      complexifyForm K D.g * D.Qκ K (fun i ↦ algebraMap ℝ K (D.rDual i)) := by
  rw [cPrime, map_add, complexifyForm_formMul_one_two, Qκ_algebraMap]

theorem exists_mem_Syzκ_Rmap_ne_zero_of_finrank_nine
    (h9 : Module.finrank ℝ
      (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) = 9) :
    ∃ s ∈ D.Syzκ K, D.Rmap K s ≠ 0 := by
  obtain ⟨s, hs, hr⟩ := D.exists_syzygy_rCoefficientMap_eq_neg_g_of_finrank_nine h9
  refine ⟨complexifyVec K s, D.complexifyVec_mem_Syzκ K hs, ?_⟩
  rw [Rmap_complexifyVec, hr, map_neg, neg_ne_zero]
  exact D.complexifyForm_g_ne_zero K

variable [FiniteDimensional ℝ K]

/-- A complexified syzygy vanishing at `pt` with nonzero `r`-weighted sum
places the transverse real cubic `cPrime` in `L · Mκ`. -/
theorem complexifyForm_cPrime_mem_LMκ (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    {s : Fin 5 → HomPolyK K} (hs : s ∈ D.Syzκ K)
    (hE : ∀ i, MvPolynomial.eval (evalPoint rho₁) (s i) = 0)
    (hR : D.Rmap K s ≠ 0) :
    complexifyForm K D.cPrime ∈ D.LMκ K rho₁ := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (D.Rmap_mem_span_g K hK hs)
  have htne : t ≠ 0 := by
    rintro rfl
    exact hR (by rw [← ht, zero_smul])
  set ĝ := complexifyForm K D.g with hĝ
  set ρ : Fin 5 → K := fun i ↦ algebraMap ℝ K (D.rDual i) with hρ
  set s' : Fin 5 → HomPolyK K := fun i ↦ s i - (t * ρ i) • ĝ with hs'
  have hsum : ∑ i, algebraMap ℝ K (D.r i) * (t * ρ i) = t := by
    have h := congrArg (algebraMap ℝ K) D.rFunctional_rDual
    rw [rFunctional_apply, map_sum, map_one] at h
    calc ∑ i, algebraMap ℝ K (D.r i) * (t * ρ i) =
        t * ∑ i, algebraMap ℝ K (D.rDual i * D.r i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, hρ]
          ring
      _ = t := by rw [h, mul_one]
  have hs'L : ∀ i, s' i ∈ linearFormsVanishingAt K (evalPoint rho₁) := by
    intro i
    rw [mem_linearFormsVanishingAt_iff]
    refine ⟨?_, ?_⟩
    · rw [hs']
      refine (D.isHomogeneous_of_mem_Syzκ K hs i).sub ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact (complexifyForm_isHomogeneous K D.g).C_mul _
    · rw [hs', map_sub, hE i, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, hĝ, D.eval_complexifyForm_g K rho₁ hgKer, mul_zero,
        sub_zero]
  have hs'R : D.Rmap K s' = 0 := by
    rw [Rmap_apply]
    simp only [hs', smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [← Rmap_apply, ← ht, hsum, sub_self]
  have hs'w : ∑ i, s' i * complexifyForm K (D.w i) =
      -(t • complexifyForm K D.cPrime) := by
    have h1 := D.sumMulMap_w_eq_of_Rmap_eq K hs ht.symm
    rw [complexifyForm_cPrime_eq, Qκ_apply]
    have hterm : ∀ i, s' i * complexifyForm K (D.w i) =
        s i * complexifyForm K (D.w i) -
          ĝ * (t • (ρ i • complexifyForm K (D.w i))) := by
      intro i
      simp only [hs', MvPolynomial.smul_eq_C_mul, map_mul]
      ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
      h1]
    rw [smul_add, neg_add, mul_smul_comm, sub_eq_add_neg]
  have hmem := D.sumMulMap_w_mem_mul_Mκ K hK
    (linearFormsVanishingAt K (evalPoint rho₁)) hs'L hs'R
  rw [hs'w] at hmem
  have hmem' := Submodule.smul_mem _ (-t⁻¹) hmem
  rwa [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ htne,
    one_smul] at hmem'

end TransverseCubic


section RealSide

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The independent pair `a` is not killed by `rho₁`. -/
theorem exists_rho₁_a_ne_zero (rho₁ : Form 1 →ₗ[ℝ] K)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) : ∃ j, rho₁ (D.a j) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmem : ∀ j, D.a j ∈ ℝ ∙ D.g := by
    intro j
    rw [← hgKer, LinearMap.mem_ker]
    exact hall j
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hmem 0)
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hmem 1)
  have hLI := Fintype.linearIndependent_iff.mp D.a_linearIndependent ![β, -α]
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [← hα, ← hβ, smul_smul, smul_smul, neg_mul, mul_comm, neg_smul,
        add_neg_cancel])
  have hβ0 : β = 0 := by simpa using hLI 0
  apply LinearIndependent.ne_zero 1 D.a_linearIndependent
  rw [← hβ, hβ0, zero_smul]

theorem rho₂_surjective (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁) : Function.Surjective rho₂ := by
  intro z
  obtain ⟨e, he⟩ := hrho₁ 1
  obtain ⟨f, hf⟩ := hrho₁ z
  exact ⟨formMul e f, by rw [hmul, he, hf, one_mul]⟩

variable [FiniteDimensional ℝ K]

/-- The quadrics of the `a`-ideal killed by `rho₂` form at most a
three-dimensional space. -/
theorem finrank_ker_rho₂_inf_le_three (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    Module.finrank ℝ ↥(LinearMap.ker rho₂ ⊓
      submoduleProduct (Submodule.span ℝ (Set.range D.a))
        (⊤ : Submodule ℝ (Form 1))) ≤ 3 := by
  set I₀ := submoduleProduct (Submodule.span ℝ (Set.range D.a))
    (⊤ : Submodule ℝ (Form 1)) with hI₀
  have hker4 : Module.finrank ℝ (LinearMap.ker rho₂) = 4 :=
    finrank_ker_formTwoEvaluation_eq_four rho₂
      (rho₂_surjective K rho₁ rho₂ hmul hrho₁) hK
  by_contra hlt
  push Not at hlt
  have hEq : LinearMap.ker rho₂ ⊓ I₀ = LinearMap.ker rho₂ :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have hle : LinearMap.ker rho₂ ≤ I₀ := by
    rw [← hEq]
    exact inf_le_right
  have hrn := finrank_map_add_finrank_inf_ker I₀ rho₂
  rw [finrank_submoduleProduct_span_pair_linear D.a_linearIndependent,
    inf_comm, hEq, hker4] at hrn
  have htop : I₀.map rho₂ = ⊤ := by
    obtain ⟨j, hj⟩ := D.exists_rho₁_a_ne_zero K rho₁ hgKer
    apply top_unique
    intro z _
    obtain ⟨f, hf⟩ := hrho₁ (z / rho₁ (D.a j))
    refine ⟨formMul (D.a j) f, ?_, ?_⟩
    · exact formMul_mem_submoduleProduct (H := Submodule.span ℝ (Set.range D.a))
        (Submodule.subset_span ⟨j, rfl⟩) (Submodule.mem_top (R := ℝ))
    · rw [hmul, hf, mul_div_cancel₀ _ hj]
  rw [htop, finrank_top, hK] at hrn
  omega

end RealSide


section PairBasis

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- There is a second linear form vanishing at `pt` independent of `g`. -/
theorem exists_h_linearFormsVanishingAt (rho₁ : Form 1 →ₗ[ℝ] K)
    (hrho₁ : Function.Surjective rho₁) :
    ∃ h ∈ linearFormsVanishingAt K (evalPoint rho₁),
      h ∉ K ∙ complexifyForm K D.g := by
  by_contra hall
  push Not at hall
  have hle : linearFormsVanishingAt K (evalPoint rho₁) ≤
      K ∙ complexifyForm K D.g := fun h hh ↦ hall h hh
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_singleton (D.complexifyForm_g_ne_zero K),
    finrank_linearFormsVanishingAt K (evalPoint_ne_zero K hrho₁)] at h1
  omega

theorem eq_zero_of_smul_g_add_smul_h {h : HomPolyK K}
    (hhg : h ∉ K ∙ complexifyForm K D.g) {α β : K}
    (h0 : α • complexifyForm K D.g + β • h = 0) : α = 0 ∧ β = 0 := by
  have hβ : β = 0 := by
    by_contra hβ
    apply hhg
    refine Submodule.mem_span_singleton.mpr ⟨-(β⁻¹ * α), ?_⟩
    have hβh : β • h = -(α • complexifyForm K D.g) :=
      eq_neg_of_add_eq_zero_right h0
    have : h = β⁻¹ • (β • h) := by
      rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [this, hβh, smul_neg, smul_smul, neg_smul]
  refine ⟨?_, hβ⟩
  rw [hβ, zero_smul, add_zero, smul_eq_zero] at h0
  exact h0.resolve_right (D.complexifyForm_g_ne_zero K)

theorem not_g_dvd_h {pt : Fin 3 → K} {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K pt)
    (hhg : h ∉ K ∙ complexifyForm K D.g) : ¬ complexifyForm K D.g ∣ h := by
  intro hdvd
  obtain ⟨c, hc⟩ := exists_C_mul_of_linear_dvd_linear
    (complexifyForm_isHomogeneous K D.g) (D.complexifyForm_g_ne_zero K)
    ((mem_linearFormsVanishingAt_iff K pt h).mp hh).1 hdvd
  apply hhg
  exact Submodule.mem_span_singleton.mpr ⟨c, by rw [MvPolynomial.smul_eq_C_mul, hc]⟩

/-- Every linear form vanishing at `pt` is a combination of `g` and
`h`. -/
theorem exists_coords_of_mem_linearFormsVanishingAt (rho₁ : Form 1 →ₗ[ℝ] K)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g) {ℓ : HomPolyK K}
    (hℓ : ℓ ∈ linearFormsVanishingAt K (evalPoint rho₁)) :
    ∃ α β : K, ℓ = α • complexifyForm K D.g + β • h := by
  set ĝ := complexifyForm K D.g
  haveI : FiniteDimensional K (Submodule.span K ({ĝ, h} : Set (HomPolyK K))) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hle : Submodule.span K ({ĝ, h} : Set (HomPolyK K)) ≤
      linearFormsVanishingAt K (evalPoint rho₁) := by
    rw [Submodule.span_le]
    rintro x hx
    rcases hx with rfl | rfl
    · exact D.complexifyForm_g_mem_linearFormsVanishingAt K rho₁ hgKer
    · exact hh
  have hlt : K ∙ ĝ < Submodule.span K ({ĝ, h} : Set (HomPolyK K)) := by
    refine lt_of_le_of_ne (Submodule.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _))) ?_
    intro heq
    apply hhg
    rw [heq]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton (D.complexifyForm_g_ne_zero K)] at h1
  have hEq : Submodule.span K ({ĝ, h} : Set (HomPolyK K)) =
      linearFormsVanishingAt K (evalPoint rho₁) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_linearFormsVanishingAt K (evalPoint_ne_zero K hrho₁)]
    omega
  rw [← hEq] at hℓ
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hℓ
  exact ⟨α, β, hαβ.symm⟩

end PairBasis


section KernelBound

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- Complexified syzygies vanishing at `pt` with vanishing `r`-weighted
sum. -/
def K₀ (pt : Fin 3 → K) : Submodule K (Fin 5 → HomPolyK K) :=
  D.Syzκ K ⊓ LinearMap.ker (Eamb K pt) ⊓ LinearMap.ker (D.Rmap K)

/-- Lift coordinate pairs to vectors `α i • ĝ + β i • h` of linear forms. -/
def pairLift (h : HomPolyK K) :
    (Fin 5 → K) × (Fin 5 → K) →ₗ[K] (Fin 5 → HomPolyK K) where
  toFun p i := p.1 i • complexifyForm K D.g + p.2 i • h
  map_add' := by
    intro p q
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
    abel
  map_smul' := by
    intro c p
    funext i
    simp [smul_add, smul_smul]

@[simp] theorem pairLift_apply (h : HomPolyK K) (p : (Fin 5 → K) × (Fin 5 → K))
    (i : Fin 5) :
    D.pairLift K h p i = p.1 i • complexifyForm K D.g + p.2 i • h := rfl

/-- `(α, β) ↦ (Qκ α, Qκ β)`. -/
def pairQ : (Fin 5 → K) × (Fin 5 → K) →ₗ[K] HomPolyK K × HomPolyK K :=
  ((D.Qκ K).comp (LinearMap.fst K _ _)).prod ((D.Qκ K).comp (LinearMap.snd K _ _))

@[simp] theorem pairQ_apply (p : (Fin 5 → K) × (Fin 5 → K)) :
    D.pairQ K p = (D.Qκ K p.1, D.Qκ K p.2) := rfl

/-- `n ↦ (-(h * n), ĝ * n)`. -/
def cofactorPair (h : HomPolyK K) : HomPolyK K →ₗ[K] HomPolyK K × HomPolyK K :=
  (-(LinearMap.mulLeft K h)).prod (LinearMap.mulLeft K (complexifyForm K D.g))

@[simp] theorem cofactorPair_apply (h n : HomPolyK K) :
    D.cofactorPair K h n = (-(h * n), complexifyForm K D.g * n) := rfl

/-- Linear forms `n` with `ĝ * n ∈ Mκ` and `h * n ∈ Mκ`. -/
def Nκ (h : HomPolyK K) : Submodule K (HomPolyK K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K 1 ⊓
    (D.Mκ K).comap (LinearMap.mulLeft K (complexifyForm K D.g)) ⊓
    (D.Mκ K).comap (LinearMap.mulLeft K h)

theorem mem_Nκ_iff (h n : HomPolyK K) :
    n ∈ D.Nκ K h ↔ n.IsHomogeneous 1 ∧ complexifyForm K D.g * n ∈ D.Mκ K ∧
      h * n ∈ D.Mκ K := by
  rw [Nκ, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.mem_comap, MvPolynomial.mem_homogeneousSubmodule,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, and_assoc]

instance finiteDimensional_Nκ (h : HomPolyK K) :
    FiniteDimensional K (D.Nκ K h) :=
  Submodule.finiteDimensional_of_le
    (S₂ := MvPolynomial.homogeneousSubmodule (Fin 3) K 1)
    (inf_le_left.trans inf_le_left)

theorem mem_K₀_iff (pt : Fin 3 → K) (s : Fin 5 → HomPolyK K) :
    s ∈ D.K₀ K pt ↔ s ∈ D.Syzκ K ∧ (∀ i, MvPolynomial.eval pt (s i) = 0) ∧
      D.Rmap K s = 0 := by
  rw [K₀, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.mem_ker, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i ↦ ?_, h3⟩
    rw [← Eamb_apply, h2]
    rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    funext i
    rw [Eamb_apply, h2 i]
    rfl

theorem K₀_le_range_pairLift (rho₁ : Form 1 →ₗ[ℝ] K)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g) :
    D.K₀ K (evalPoint rho₁) ≤ LinearMap.range (D.pairLift K h) := by
  intro s hs
  obtain ⟨hsyz, hE, _⟩ := (D.mem_K₀_iff K _ s).mp hs
  have hcoord : ∀ i, ∃ α β : K, s i = α • complexifyForm K D.g + β • h := by
    intro i
    refine D.exists_coords_of_mem_linearFormsVanishingAt K rho₁ hrho₁ hgKer hh hhg ?_
    rw [mem_linearFormsVanishingAt_iff]
    exact ⟨D.isHomogeneous_of_mem_Syzκ K hsyz i, hE i⟩
  choose α β hαβ using hcoord
  exact ⟨(α, β), funext fun i ↦ (hαβ i).symm⟩

theorem comap_pairLift_K₀_spec (pt : Fin 3 → K) {h : HomPolyK K}
    (hhg : h ∉ K ∙ complexifyForm K D.g)
    {p : (Fin 5 → K) × (Fin 5 → K)}
    (hp : p ∈ (D.K₀ K pt).comap (D.pairLift K h)) :
    D.rκ K p.1 = 0 ∧ D.rκ K p.2 = 0 ∧
      complexifyForm K D.g * D.Qκ K p.1 + h * D.Qκ K p.2 = 0 := by
  rw [Submodule.mem_comap, mem_K₀_iff] at hp
  obtain ⟨hsyz, _, hR⟩ := hp
  have hR' : (∑ i, p.1 i * algebraMap ℝ K (D.r i)) • complexifyForm K D.g +
      (∑ i, p.2 i * algebraMap ℝ K (D.r i)) • h = 0 := by
    rw [← hR, Rmap_apply]
    simp only [pairLift_apply, smul_add, Finset.sum_add_distrib, smul_smul,
      Finset.sum_smul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  obtain ⟨h1, h2⟩ := D.eq_zero_of_smul_g_add_smul_h K hhg hR'
  refine ⟨h1, h2, ?_⟩
  have hw := D.sumMulMap_w_eq_of_Rmap_eq K hsyz (t := 0) (by rw [hR, zero_smul])
  rw [zero_smul, neg_zero] at hw
  rw [← hw, Qκ_apply, Qκ_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pairLift_apply, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm]

variable [FiniteDimensional ℝ K]

theorem eq_zero_of_pairQ_eq_zero (hK : Module.finrank ℝ K = 2)
    (pt : Fin 3 → K) {h : HomPolyK K}
    (hhg : h ∉ K ∙ complexifyForm K D.g)
    {p : (Fin 5 → K) × (Fin 5 → K)}
    (hp : p ∈ (D.K₀ K pt).comap (D.pairLift K h)) (h0 : D.pairQ K p = 0) :
    p = 0 := by
  obtain ⟨h1, h2, _⟩ := D.comap_pairLift_K₀_spec K pt hhg hp
  rw [pairQ_apply, Prod.mk_eq_zero] at h0
  exact Prod.ext (D.eq_zero_of_rκ_eq_zero_of_Qκ_eq_zero K hK h1 h0.1)
    (D.eq_zero_of_rκ_eq_zero_of_Qκ_eq_zero K hK h2 h0.2)

theorem map_pairQ_le_map_cofactorPair (hK : Module.finrank ℝ K = 2)
    (pt : Fin 3 → K) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K pt)
    (hhg : h ∉ K ∙ complexifyForm K D.g) :
    ((D.K₀ K pt).comap (D.pairLift K h)).map (D.pairQ K) ≤
      (D.Nκ K h).map (D.cofactorPair K h) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2, hrel⟩ := D.comap_pairLift_K₀_spec K pt hhg hp
  set ĝ := complexifyForm K D.g with hĝ
  have hdvd : ĝ ∣ h * D.Qκ K p.2 :=
    ⟨-(D.Qκ K p.1), by linear_combination hrel⟩
  have hdvd' : ĝ ∣ D.Qκ K p.2 :=
    (dvd_or_dvd_of_linear_dvd_mul (complexifyForm_isHomogeneous K D.g)
      (D.complexifyForm_g_ne_zero K) hdvd).resolve_left (D.not_g_dvd_h K hh hhg)
  obtain ⟨n, hn⟩ := hdvd'
  have hnhom : n.IsHomogeneous 1 := by
    apply isHomogeneous_of_linear_mul K (complexifyForm_isHomogeneous K D.g)
      (D.complexifyForm_g_ne_zero K)
    rw [← hn]
    exact D.isHomogeneous_Qκ K p.2
  have hQ1 : D.Qκ K p.1 = -(h * n) := by
    have h0 : ĝ * (D.Qκ K p.1 + h * n) = 0 := by
      rw [hn] at hrel
      linear_combination hrel
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 (D.complexifyForm_g_ne_zero K)
    · exact eq_neg_of_add_eq_zero_left h0
  refine ⟨n, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_Nκ_iff]
    refine ⟨hnhom, ?_, ?_⟩
    · rw [← hn]
      exact D.Qκ_mem_Mκ_of_rκ_eq_zero K hK h2
    · rw [← neg_neg (h * n), ← hQ1]
      exact Submodule.neg_mem _ (D.Qκ_mem_Mκ_of_rκ_eq_zero K hK h1)
  · rw [cofactorPair_apply, pairQ_apply, hQ1, hn]

theorem finrank_K₀_le_finrank_Nκ (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g) :
    Module.finrank K (D.K₀ K (evalPoint rho₁)) ≤ Module.finrank K (D.Nκ K h) := by
  set S' := (D.K₀ K (evalPoint rho₁)).comap (D.pairLift K h)
  have hmap : S'.map (D.pairLift K h) = D.K₀ K (evalPoint rho₁) :=
    Submodule.map_comap_eq_self (D.K₀_le_range_pairLift K rho₁ hrho₁ hgKer hh hhg)
  have h1 : Module.finrank K (D.K₀ K (evalPoint rho₁)) ≤ Module.finrank K S' := by
    rw [← hmap]
    exact Submodule.finrank_map_le _ _
  have hinj : Function.Injective ((D.pairQ K).domRestrict S') := by
    intro p q hpq
    apply Subtype.ext
    have hd : D.pairQ K ((p : (Fin 5 → K) × (Fin 5 → K)) - q) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hpq
    exact sub_eq_zero.mp
      (D.eq_zero_of_pairQ_eq_zero K hK _ hhg (S'.sub_mem p.2 q.2) hd)
  have h2 : Module.finrank K S' = Module.finrank K (S'.map (D.pairQ K)) := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj hinj).symm
  have h3 : Module.finrank K (S'.map (D.pairQ K)) ≤
      Module.finrank K ((D.Nκ K h).map (D.cofactorPair K h)) :=
    Submodule.finrank_mono (D.map_pairQ_le_map_cofactorPair K hK _ hh hhg)
  have h4 : Module.finrank K ((D.Nκ K h).map (D.cofactorPair K h)) ≤
      Module.finrank K (D.Nκ K h) :=
    Submodule.finrank_map_le _ _
  omega

theorem exists_ne_zero_mem_Nκ_of_K₀_ne_bot (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g)
    (hne : D.K₀ K (evalPoint rho₁) ≠ ⊥) :
    ∃ n ∈ D.Nκ K h, n ≠ 0 := by
  set S' := (D.K₀ K (evalPoint rho₁)).comap (D.pairLift K h)
  have hmap : S'.map (D.pairLift K h) = D.K₀ K (evalPoint rho₁) :=
    Submodule.map_comap_eq_self (D.K₀_le_range_pairLift K rho₁ hrho₁ hgKer hh hhg)
  have hS' : S' ≠ ⊥ := by
    intro hbot
    apply hne
    rw [← hmap, hbot, Submodule.map_bot]
  obtain ⟨p, hp, hpne⟩ := S'.ne_bot_iff.mp hS'
  have hQne : D.pairQ K p ≠ 0 := fun h0 ↦
    hpne (D.eq_zero_of_pairQ_eq_zero K hK _ hhg hp h0)
  obtain ⟨n, hn, hnQ⟩ := D.map_pairQ_le_map_cofactorPair K hK _ hh hhg ⟨p, hp, rfl⟩
  refine ⟨n, hn, ?_⟩
  rintro rfl
  apply hQne
  rw [← hnQ, map_zero]

end KernelBound


section NκBound

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The `K`-span of the complexified linear pair `a`. -/
def Iκ : Submodule K (HomPolyK K) :=
  Submodule.span K (Set.range fun j ↦ complexifyForm K (D.a j))

theorem complexifyForm_a_mem_Iκ (j : Fin 2) : complexifyForm K (D.a j) ∈ D.Iκ K :=
  Submodule.subset_span ⟨j, rfl⟩

instance finiteDimensional_Iκ : FiniteDimensional K (D.Iκ K) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

instance finiteDimensional_Mκ : FiniteDimensional K (D.Mκ K) :=
  finiteDimensional_span_image _ _

/-- A common zero of the complexified pair `a`. -/
theorem exists_common_zero_a :
    ∃ P : Fin 3 → K, P ≠ 0 ∧ ∀ j, MvPolynomial.eval P (complexifyForm K (D.a j)) = 0 := by
  obtain ⟨P, hP, hPa⟩ := exists_common_zero_of_two_linear_forms K
    (fun j k ↦ algebraMap ℝ K (taggedStandardLinearBasis.repr (D.a j) k))
  refine ⟨P, hP, fun j ↦ ?_⟩
  rw [eval_complexifyForm_eq_sum]
  exact hPa j

/-- Elements of `Mκ` vanish at every common zero of `a`. -/
theorem eval_eq_zero_of_mem_Mκ {P : Fin 3 → K}
    (hPa : ∀ j, MvPolynomial.eval P (complexifyForm K (D.a j)) = 0)
    {m : HomPolyK K} (hm : m ∈ D.Mκ K) : MvPolynomial.eval P m = 0 := by
  have hlin : Submodule.span ℝ (Set.range D.a) ≤
      LinearMap.ker (evalLinear P ∘ₗ complexifyForm K (d := 1)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, evalLinear_apply]
    exact hPa j
  have hquad : submoduleProduct (Submodule.span ℝ (Set.range D.a))
      (⊤ : Submodule ℝ (Form 1)) ≤
        LinearMap.ker (evalLinear P ∘ₗ complexifyForm K (d := 2)) := by
    rw [submoduleProduct, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, evalLinear_apply]
    change MvPolynomial.eval P (complexifyForm K (formMul (x.1 : Form 1) (x.2 : Form 1))) = 0
    rw [complexifyForm_formMul, map_mul]
    have h1 := hlin x.1.2
    rw [LinearMap.mem_ker, LinearMap.comp_apply, evalLinear_apply] at h1
    rw [h1, zero_mul]
  have hle : D.Mκ K ≤ LinearMap.ker (evalK K P) := by
    rw [Mκ, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, evalK_apply]
    have h := hquad (D.M_le_submoduleProduct hm)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, evalLinear_apply] at h
    exact h
  have := hle hm
  rwa [LinearMap.mem_ker, evalK_apply] at this

variable [FiniteDimensional ℝ K]

theorem linearIndependent_complexifyForm_a (hK : Module.finrank ℝ K = 2) :
    LinearIndependent K (fun j ↦ complexifyForm K (D.a j)) :=
  LinearIndependent.of_splitsNonreal hK (complexifyForm_splitsNonreal K hK 1)
    D.a_linearIndependent

theorem finrank_Iκ (hK : Module.finrank ℝ K = 2) : Module.finrank K (D.Iκ K) = 2 := by
  rw [Iκ, finrank_span_eq_card (D.linearIndependent_complexifyForm_a K hK),
    Fintype.card_fin]

theorem finrank_Mκ (hK : Module.finrank ℝ K = 2) : Module.finrank K (D.Mκ K) = 4 := by
  rw [Mκ, finrank_span_image_of_splitsNonreal hK (complexifyForm_splitsNonreal K hK 2),
    D.finrank_M]

theorem not_a_dvd_a (hK : Module.finrank ℝ K = 2) :
    ¬ complexifyForm K (D.a 1) ∣ complexifyForm K (D.a 0) := by
  intro hdvd
  have hne : complexifyForm K (D.a 1) ≠ 0 := by
    rw [Ne, complexifyForm_eq_zero_iff]
    exact LinearIndependent.ne_zero 1 D.a_linearIndependent
  obtain ⟨c, hc⟩ := exists_C_mul_of_linear_dvd_linear
    (complexifyForm_isHomogeneous K (D.a 1)) hne
    (complexifyForm_isHomogeneous K (D.a 0)) hdvd
  have hLI := Fintype.linearIndependent_iff.mp
    (D.linearIndependent_complexifyForm_a K hK) ![1, -c]
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_smul, neg_smul]
      rw [hc, MvPolynomial.smul_eq_C_mul, add_neg_cancel])
  have := hLI 0
  simp at this

/-- The linear forms vanishing at a common zero of `a` are exactly the
span of `a`. -/
theorem Iκ_eq_linearFormsVanishingAt (hK : Module.finrank ℝ K = 2)
    {P : Fin 3 → K} (hP : P ≠ 0)
    (hPa : ∀ j, MvPolynomial.eval P (complexifyForm K (D.a j)) = 0) :
    D.Iκ K = linearFormsVanishingAt K P := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Iκ, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_linearFormsVanishingAt_iff]
    exact ⟨complexifyForm_isHomogeneous K (D.a j), hPa j⟩
  · rw [finrank_linearFormsVanishingAt K hP, D.finrank_Iκ K hK]

theorem not_linearFormsVanishingAt_le_Iκ (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    ¬ linearFormsVanishingAt K (evalPoint rho₁) ≤ D.Iκ K := by
  intro hle
  have hEq : linearFormsVanishingAt K (evalPoint rho₁) = D.Iκ K := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_linearFormsVanishingAt K (evalPoint_ne_zero K hrho₁), D.finrank_Iκ K hK]
  obtain ⟨j, hj⟩ := D.exists_rho₁_a_ne_zero K rho₁ hgKer
  apply hj
  have hmem : complexifyForm K (D.a j) ∈ linearFormsVanishingAt K (evalPoint rho₁) := by
    rw [hEq]
    exact D.complexifyForm_a_mem_Iκ K j
  rw [mem_linearFormsVanishingAt_iff, eval_complexifyForm_one] at hmem
  exact hmem.2

theorem not_Iκ_le_linearFormsVanishingAt (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    ¬ D.Iκ K ≤ linearFormsVanishingAt K (evalPoint rho₁) := by
  intro hle
  apply D.not_linearFormsVanishingAt_le_Iκ K hK rho₁ hrho₁ hgKer
  rw [Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_linearFormsVanishingAt K (evalPoint_ne_zero K hrho₁), D.finrank_Iκ K hK])]

theorem Nκ_le_Iκ (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g) :
    D.Nκ K h ≤ D.Iκ K := by
  obtain ⟨P, hP, hPa⟩ := D.exists_common_zero_a K
  have hIκ := D.Iκ_eq_linearFormsVanishingAt K hK hP hPa
  obtain ⟨ℓ₀, hℓ₀, hℓ₀I⟩ : ∃ ℓ₀ ∈ linearFormsVanishingAt K (evalPoint rho₁),
      ℓ₀ ∉ D.Iκ K := by
    by_contra hall
    push Not at hall
    exact D.not_linearFormsVanishingAt_le_Iκ K hK rho₁ hrho₁ hgKer
      fun ℓ hℓ ↦ hall ℓ hℓ
  have hℓ₀P : MvPolynomial.eval P ℓ₀ ≠ 0 := by
    intro h0
    apply hℓ₀I
    rw [hIκ, mem_linearFormsVanishingAt_iff]
    exact ⟨((mem_linearFormsVanishingAt_iff K _ _).mp hℓ₀).1, h0⟩
  obtain ⟨α, β, hαβ⟩ := D.exists_coords_of_mem_linearFormsVanishingAt K rho₁ hrho₁
    hgKer hh hhg hℓ₀
  intro n hn
  obtain ⟨hnhom, hng, hnh⟩ := (D.mem_Nκ_iff K h n).mp hn
  have hprod : n * ℓ₀ ∈ D.Mκ K := by
    rw [hαβ, mul_add, mul_smul_comm, mul_smul_comm, mul_comm n, mul_comm n]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hng) (Submodule.smul_mem _ _ hnh)
  have hev := D.eval_eq_zero_of_mem_Mκ K hPa hprod
  rw [map_mul] at hev
  rw [hIκ, mem_linearFormsVanishingAt_iff]
  exact ⟨hnhom, (mul_eq_zero.mp hev).resolve_right hℓ₀P⟩

/-- The obstruction space `Nκ` is at most a line. -/
theorem finrank_Nκ_le_one (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) {h : HomPolyK K}
    (hh : h ∈ linearFormsVanishingAt K (evalPoint rho₁))
    (hhg : h ∉ K ∙ complexifyForm K D.g) :
    Module.finrank K (D.Nκ K h) ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set L := linearFormsVanishingAt K (evalPoint rho₁) with hL
  set â : Fin 2 → HomPolyK K := fun j ↦ complexifyForm K (D.a j) with hâ
  have hâne : ∀ j, â j ≠ 0 := by
    intro j
    rw [hâ, Ne, complexifyForm_eq_zero_iff]
    exact LinearIndependent.ne_zero j D.a_linearIndependent
  have hNκ : D.Nκ K h = D.Iκ K := by
    apply Submodule.eq_of_le_of_finrank_le
      (D.Nκ_le_Iκ K hK rho₁ hrho₁ hgKer hh hhg)
    rw [D.finrank_Iκ K hK]
    omega
  have hamem : ∀ j, complexifyForm K D.g * â j ∈ D.Mκ K ∧ h * â j ∈ D.Mκ K := by
    intro j
    have := (D.mem_Nκ_iff K h (â j)).mp (hNκ ▸ D.complexifyForm_a_mem_Iκ K j)
    exact this.2
  set A : Fin 2 → Submodule K (HomPolyK K) :=
    fun j ↦ L.map (LinearMap.mulLeft K (â j)) with hA
  have hAle : ∀ j, A j ≤ D.Mκ K := by
    rintro j _ ⟨ℓ, hℓ, rfl⟩
    obtain ⟨α, β, hαβ⟩ := D.exists_coords_of_mem_linearFormsVanishingAt K rho₁ hrho₁
      hgKer hh hhg hℓ
    rw [LinearMap.mulLeft_apply, hαβ, mul_add, mul_smul_comm, mul_smul_comm,
      mul_comm (â j), mul_comm (â j)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hamem j).1)
      (Submodule.smul_mem _ _ (hamem j).2)
  have hAdim : ∀ j, Module.finrank K (A j) = 2 := by
    intro j
    rw [hA]
    rw [← (Submodule.equivMapOfInjective (LinearMap.mulLeft K (â j))
      (mul_right_injective₀ (hâne j)) L).finrank_eq]
    exact finrank_linearFormsVanishingAt K (evalPoint_ne_zero K hrho₁)
  have hAinf : A 0 ⊓ A 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨ℓ, hℓ, hx0⟩, ⟨ℓ', hℓ'L, hx1⟩⟩
    rw [LinearMap.mulLeft_apply] at hx0 hx1
    have hdvd : â 1 ∣ â 0 * ℓ := ⟨ℓ', by rw [hx0, hx1]⟩
    have hdvd' : â 1 ∣ ℓ :=
      (dvd_or_dvd_of_linear_dvd_mul (complexifyForm_isHomogeneous K (D.a 1))
        (hâne 1) hdvd).resolve_left (D.not_a_dvd_a K hK)
    obtain ⟨μ, hμ⟩ := exists_C_mul_of_linear_dvd_linear
      (complexifyForm_isHomogeneous K (D.a 1)) (hâne 1)
      ((mem_linearFormsVanishingAt_iff K _ _).mp hℓ).1 hdvd'
    have hℓ' : ℓ' = MvPolynomial.C μ * â 0 := by
      have h0 : â 1 * (ℓ' - MvPolynomial.C μ * â 0) = 0 := by
        rw [hμ] at hx0
        rw [← hx1] at hx0
        linear_combination -hx0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 (hâne 1)
      · exact sub_eq_zero.mp h0
    have hμ0 : μ = 0 := by
      by_contra hμ0
      apply D.not_Iκ_le_linearFormsVanishingAt K hK rho₁ hrho₁ hgKer
      rw [Iκ, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      fin_cases j
      · have : complexifyForm K (D.a 0) = μ⁻¹ • ℓ' := by
          rw [hℓ', MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hμ0, map_one, one_mul]
        show complexifyForm K (D.a 0) ∈ L
        rw [this]
        exact Submodule.smul_mem _ _ hℓ'L
      · have : complexifyForm K (D.a 1) = μ⁻¹ • ℓ := by
          rw [hμ, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hμ0, map_one, one_mul]
        show complexifyForm K (D.a 1) ∈ L
        rw [this]
        exact Submodule.smul_mem _ _ hℓ
    rw [Submodule.mem_bot, ← hx0, hμ, hμ0, map_zero, zero_mul, mul_zero]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (A 0) (A 1)
  rw [hAinf, finrank_bot, hAdim, hAdim] at hsup
  have hsupEq : A 0 ⊔ A 1 = D.Mκ K := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le (hAle 0) (hAle 1))
    rw [D.finrank_Mκ K hK]
    omega
  have hMκker : ∀ m ∈ D.Mκ K, MvPolynomial.eval (evalPoint rho₁) m = 0 := by
    intro m hm
    rw [← hsupEq] at hm
    have hle : A 0 ⊔ A 1 ≤ LinearMap.ker (evalK K (evalPoint rho₁)) := by
      refine sup_le ?_ ?_ <;>
      · rintro _ ⟨ℓ, hℓ, rfl⟩
        rw [LinearMap.mem_ker, evalK_apply, LinearMap.mulLeft_apply,
          map_mul, ((mem_linearFormsVanishingAt_iff K _ _).mp hℓ).2, mul_zero]
    have := hle hm
    rwa [LinearMap.mem_ker, evalK_apply] at this
  have hMle : D.M ≤ LinearMap.ker rho₂ ⊓
      submoduleProduct (Submodule.span ℝ (Set.range D.a)) (⊤ : Submodule ℝ (Form 1)) := by
    intro m hm
    refine ⟨?_, D.M_le_submoduleProduct hm⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← eval_complexifyForm_two rho₁ rho₂ hmul]
    exact hMκker _ (D.complexifyForm_mem_Mκ K hm)
  have h1 := Submodule.finrank_mono hMle
  have h2 := D.finrank_ker_rho₂_inf_le_three K hK rho₁ rho₂ hmul hrho₁ hgKer
  rw [D.finrank_M] at h1
  omega

end NκBound


section Count

variable (K : Type*) [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]

/-- (N1) The evaluation-and-`r` kernel inside the complexified syzygies is
at most a line. -/
theorem finrank_K₀_le_one (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g) :
    Module.finrank K (D.K₀ K (evalPoint rho₁)) ≤ 1 := by
  obtain ⟨h, hh, hhg⟩ := D.exists_h_linearFormsVanishingAt K rho₁ hrho₁
  exact (D.finrank_K₀_le_finrank_Nκ K hK rho₁ hrho₁ hgKer hh hhg).trans
    (D.finrank_Nκ_le_one K hK rho₁ rho₂ hmul hrho₁ hgKer hh hhg)

/-- A nonzero `K₀` produces a nonzero linear form `n` with `n · L ⊆ Mκ`. -/
theorem exists_obstruction_of_K₀_ne_bot (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    (hne : D.K₀ K (evalPoint rho₁) ≠ ⊥) :
    ∃ n : HomPolyK K, n.IsHomogeneous 1 ∧ n ≠ 0 ∧
      ∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
        MvPolynomial.eval (evalPoint rho₁) ℓ = 0 → n * ℓ ∈ D.Mκ K := by
  obtain ⟨h, hh, hhg⟩ := D.exists_h_linearFormsVanishingAt K rho₁ hrho₁
  obtain ⟨n, hn, hn0⟩ :=
    D.exists_ne_zero_mem_Nκ_of_K₀_ne_bot K hK rho₁ hrho₁ hgKer hh hhg hne
  obtain ⟨hhom, hng, hnh⟩ := (D.mem_Nκ_iff K h n).mp hn
  refine ⟨n, hhom, hn0, fun ℓ hℓ hℓ0 ↦ ?_⟩
  obtain ⟨α, β, hαβ⟩ := D.exists_coords_of_mem_linearFormsVanishingAt K rho₁ hrho₁
    hgKer hh hhg ((mem_linearFormsVanishingAt_iff K _ ℓ).mpr ⟨hℓ, hℓ0⟩)
  rw [hαβ, mul_add, mul_smul_comm, mul_smul_comm, mul_comm n, mul_comm n]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hng) (Submodule.smul_mem _ _ hnh)

/-- (N3) The dimension count at a nonreal residue, assuming the hard
lemma (File C2) as a hypothesis. -/
theorem three_le_finrank_evaluatedLinearSyzygySpan_of_nonreal_of_hardLemma
    (hK : Module.finrank ℝ K = 2)
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1, rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hgKer : LinearMap.ker rho₁ = ℝ ∙ D.g)
    (hhard : ∀ (n : HomPolyK K), n.IsHomogeneous 1 → n ≠ 0 →
        (∀ ℓ : HomPolyK K, ℓ.IsHomogeneous 1 →
          MvPolynomial.eval (evalPoint rho₁) ℓ = 0 → n * ℓ ∈ D.Mκ K) →
        ∀ c' : Form 3, (∀ q : Form 2, c' ≠ formMul D.g q) →
          complexifyForm K c' ∈ D.LMκ K rho₁ →
          Module.finrank ℝ (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) ≤ 8) :
    3 ≤ Module.finrank K (evaluatedLinearSyzygySpan rho₁ D.u) := by
  rw [D.evaluatedLinearSyzygySpan_eq_map K rho₁]
  set pt := evalPoint rho₁ with hpt
  set Syz := D.Syzκ K with hSyz
  set E := Eamb K pt with hE
  set R := D.Rmap K with hR
  have hS := finrank_map_add_finrank_inf_ker Syz E
  have hS' := finrank_map_add_finrank_inf_ker Syz R
  have hk := finrank_map_add_finrank_inf_ker (Syz ⊓ LinearMap.ker E) R
  have hε : Module.finrank K (Syz.map R) ≤ 1 :=
    D.finrank_map_Rmap_le_one K hK le_rfl
  have hε' : Module.finrank K ((Syz ⊓ LinearMap.ker E).map R) ≤
      Module.finrank K (Syz.map R) :=
    Submodule.finrank_mono (Submodule.map_mono inf_le_left)
  have hs₀ : Module.finrank ℝ D.S₀ ≤ Module.finrank K ↥(Syz ⊓ LinearMap.ker R) :=
    D.finrank_S₀_le_finrank_inf_ker_Rmap K hK
  have h3 := D.three_le_finrank_S₀
  have hk₀ : Module.finrank K ↥(Syz ⊓ LinearMap.ker E ⊓ LinearMap.ker R) ≤ 1 :=
    D.finrank_K₀_le_one K hK rho₁ rho₂ hmul hrho₁ hgKer
  have hS₀add := D.finrank_S₀_add
  have hle9 := D.finrank_submoduleProduct_M_le_nine
  by_cases hε'0 : Module.finrank K ((Syz ⊓ LinearMap.ker E).map R) = 0
  · by_cases h4 : 4 ≤ Module.finrank ℝ D.S₀
    · omega
    · have h9 : Module.finrank ℝ
          (submoduleProduct D.M (⊤ : Submodule ℝ (Form 1))) = 9 := by omega
      obtain ⟨s, hs, hsR⟩ := D.exists_mem_Syzκ_Rmap_ne_zero_of_finrank_nine K h9
      have hε1 : 1 ≤ Module.finrank K (Syz.map R) :=
        one_le_finrank_of_mem_ne_zero ⟨s, hs, rfl⟩ hsR
      omega
  · have hne : (Syz ⊓ LinearMap.ker E).map R ≠ ⊥ := fun hbot ↦
      hε'0 (by rw [hbot, finrank_bot])
    obtain ⟨_, ⟨s, hs, rfl⟩, hsR⟩ := (Submodule.ne_bot_iff _).mp hne
    by_cases hK₀ : D.K₀ K pt = ⊥
    · have h0 : Module.finrank K ↥(Syz ⊓ LinearMap.ker E ⊓ LinearMap.ker R) = 0 := by
        change Module.finrank K (D.K₀ K pt) = 0
        rw [hK₀, finrank_bot]
      omega
    · obtain ⟨n, hn1, hn2, hn3⟩ :=
        D.exists_obstruction_of_K₀_ne_bot K hK rho₁ hrho₁ hgKer hK₀
      have hsE : ∀ i, MvPolynomial.eval pt (s i) = 0 := by
        intro i
        have h : E s = 0 := hs.2
        rw [← Eamb_apply, ← hE, h]
        rfl
      have hc' := D.complexifyForm_cPrime_mem_LMκ K hK rho₁ hgKer hs.1 hsE hsR
      have h8 := hhard n hn1 hn2 hn3 D.cPrime D.cPrime_not_dvd hc'
      have h4 := D.four_le_finrank_S₀_of_product_le_eight h8
      omega

end Count

end CommonFactor44SyzygyData

end TernarySextic
