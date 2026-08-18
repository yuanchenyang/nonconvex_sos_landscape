import TernarySextic.TernarySexticProof.ProductSpaces

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Rank-one linear maps into a dual, and the factorization interface used by
the rank-one `(2,3)` Hankel contraction. -/

structure RankOneLinearMapFactor
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (D : V →ₗ[ℝ] Module.Dual ℝ W) where
  left : Module.Dual ℝ V
  right : Module.Dual ℝ W
  left_ne_zero : left ≠ 0
  right_ne_zero : right ≠ 0
  apply_eq : ∀ v w, D v w = left v * right w

/-- A nonzero rank-one map into a dual is an outer product of two nonzero
linear functionals. -/
theorem rankOne_linearMap_factor
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V]
    (D : V →ₗ[ℝ] Module.Dual ℝ W)
    (hrank : Module.finrank ℝ (LinearMap.range D) = 1) :
    Nonempty (RankOneLinearMapFactor D) := by
  classical
  have hDne : D ≠ 0 := by
    intro hD
    have : Module.finrank ℝ (LinearMap.range D) = 0 := by
      rw [hD]
      simp
    omega
  have hexv : ∃ v : V, D v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hDne
    ext v w
    have hv := hnone v
    exact LinearMap.congr_fun hv w
  rcases hexv with ⟨v0, hv0⟩
  have hexw : ∃ w : W, D v0 w ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hv0
    ext w
    exact hnone w
  rcases hexw with ⟨w0, hvw⟩
  let left : Module.Dual ℝ V := {
    toFun := fun v ↦ D v w0
    map_add' := by intro v v'; simp
    map_smul' := by intro a v; simp }
  let right : Module.Dual ℝ W := (D v0 w0)⁻¹ • D v0
  have hspan_le : ℝ ∙ D v0 ≤ LinearMap.range D := by
    refine Submodule.span_le.mpr ?_
    intro phi hphi
    rcases hphi with rfl
    exact ⟨v0, rfl⟩
  have hspan_rank : Module.finrank ℝ (ℝ ∙ D v0) = 1 :=
    finrank_span_singleton hv0
  have hspan_eq : ℝ ∙ D v0 = LinearMap.range D :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_rank, hrank])
  have hmultiple : ∀ v : V, ∃ a : ℝ, a • D v0 = D v := by
    intro v
    have hv : D v ∈ ℝ ∙ D v0 := by
      rw [hspan_eq]
      exact ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.mp hv
  have hleft : left ≠ 0 := by
    intro hz
    have hzv := LinearMap.congr_fun hz v0
    exact hvw (by simpa [left] using hzv)
  have hright : right ≠ 0 := by
    intro hz
    have hzw := LinearMap.congr_fun hz w0
    have : (D v0 w0)⁻¹ * D v0 w0 = 0 := by
      simpa [right] using hzw
    field_simp [hvw] at this
    exact one_ne_zero this
  refine ⟨⟨left, right, hleft, hright, ?_⟩⟩
  intro v w
  rcases hmultiple v with ⟨a, ha⟩
  have ha0 : a * D v0 w0 = D v w0 := by
    have := congrArg (fun phi : Module.Dual ℝ W ↦ phi w0) ha
    simpa using this
  have haw : a * D v0 w = D v w := by
    have := congrArg (fun phi : Module.Dual ℝ W ↦ phi w) ha
    simpa using this
  change D v w = D v w0 * ((D v0 w0)⁻¹ * D v0 w)
  rw [← ha0, ← haw]
  field_simp [hvw]

/-- Reassociation identity characterizing a `(2,3)` Hankel pairing. -/
def IsHankelTwoThree
    (D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)) : Prop :=
  ∀ (a b : Form 2) (x : Form 1),
    D a (formMul x b) = D b (formMul x a)

theorem commonFactorContractionPairing_isHankelTwoThree
    (lambda : ApolarFunctional) (ell : Form 1) :
    IsHankelTwoThree
      ((apolarPairingAt lambda 3 3).comp (formMulLeft ell)) := by
  intro a b x
  change lambda (ell.1 * a.1 * (x.1 * b.1)) =
    lambda (ell.1 * b.1 * (x.1 * a.1))
  congr 1
  ring

def linearProductSpan : Submodule ℝ (Form 2) :=
  submoduleProduct (⊤ : Submodule ℝ (Form 1))
    (⊤ : Submodule ℝ (Form 1))

def linearQuadraticProductSpan : Submodule ℝ (Form 3) :=
  submoduleProduct (⊤ : Submodule ℝ (Form 1))
    (⊤ : Submodule ℝ (Form 2))

structure PurePowerTwoThreeFactor
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D) where
  linear : Module.Dual ℝ (Form 1)
  scale : ℝ
  linear_ne_zero : linear ≠ 0
  scale_ne_zero : scale ≠ 0
  quadratic_apply : ∀ x y : Form 1,
    F.left (formMul x y) =
      scale * linear x * linear y
  cubic_apply : ∀ x y z : Form 1,
    F.right (formMul x (formMul y z)) =
      scale * linear x * linear y * linear z

private theorem quadraticFunctional_eq_zero_of_products
    (phi : Module.Dual ℝ (Form 2))
    (hspan : linearProductSpan = ⊤)
    (hzero : ∀ x y : Form 1, phi (formMul x y) = 0) :
    phi = 0 := by
  have hle : linearProductSpan ≤ LinearMap.ker phi := by
    refine Submodule.span_le.mpr ?_
    rintro q ⟨x, rfl⟩
    exact hzero x.1 x.2
  have hker : LinearMap.ker phi = ⊤ := by
    apply top_unique
    simpa [hspan] using hle
  exact LinearMap.ker_eq_top.mp hker

private theorem cubicFunctional_eq_zero_of_products
    (phi : Module.Dual ℝ (Form 3))
    (hspan : linearQuadraticProductSpan = ⊤)
    (hzero : ∀ x : Form 1, ∀ q : Form 2, phi (formMul x q) = 0) :
    phi = 0 := by
  have hle : linearQuadraticProductSpan ≤ LinearMap.ker phi := by
    refine Submodule.span_le.mpr ?_
    rintro q ⟨x, rfl⟩
    exact hzero x.1 x.2
  have hker : LinearMap.ker phi = ⊤ := by
    apply top_unique
    simpa [hspan] using hle
  exact LinearMap.ker_eq_top.mp hker

/-- A rank-one Hankel outer product is made of powers of one nonzero linear
functional. Product-spanning is explicit here and discharged below for forms. -/
theorem purePowers_of_hankel_two_three_factor_of_spans
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D)
    (hHankel : IsHankelTwoThree D)
    (hspan₂ : linearProductSpan = ⊤)
    (hspan₃ : linearQuadraticProductSpan = ⊤) :
    Nonempty (PurePowerTwoThreeFactor F) := by
  classical
  have hbex : ∃ b : Form 2, F.left b ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply F.left_ne_zero
    ext b
    exact hnone b
  rcases hbex with ⟨b, hb⟩
  let a : Module.Dual ℝ (Form 1) := {
    toFun := fun x ↦ (F.left b)⁻¹ * F.right (formMul x b)
    map_add' := by
      intro x y
      simp [formMul_add_left, mul_add]
    map_smul' := by
      intro r x
      simp [formMul_smul_left]
      ring }
  have hright : ∀ x : Form 1, ∀ c : Form 2,
      F.right (formMul x c) = a x * F.left c := by
    intro x c
    have hh := hHankel c b x
    rw [F.apply_eq, F.apply_eq] at hh
    dsimp [a]
    field_simp [hb]
    nlinarith
  have hane : a ≠ 0 := by
    intro ha
    apply F.right_ne_zero
    apply cubicFunctional_eq_zero_of_products F.right hspan₃
    intro x c
    rw [hright x c]
    have hax := LinearMap.congr_fun ha x
    simp only [LinearMap.zero_apply] at hax
    rw [hax, zero_mul]
  have hxex : ∃ x : Form 1, a x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hane
    ext x
    exact hnone x
  rcases hxex with ⟨x₀, hx₀⟩
  have hcross (x y t : Form 1) :
      a x * F.left (formMul y t) =
        a y * F.left (formMul x t) := by
    have hp :
        F.right (formMul x (formMul y t)) =
          F.right (formMul y (formMul x t)) := by
      congr 1
      apply Subtype.ext
      simp [formMul]
      ring
    rw [hright x (formMul y t), hright y (formMul x t)] at hp
    exact hp
  let scale : ℝ := F.left (formMul x₀ x₀) / (a x₀) ^ 2
  have hleft : ∀ x y : Form 1,
      F.left (formMul x y) = scale * a x * a y := by
    intro x y
    have h₁ := hcross x x₀ y
    have h₂ := hcross y x₀ x₀
    have hcomm : F.left (formMul y x₀) = F.left (formMul x₀ y) := by
      congr 1
      apply Subtype.ext
      exact formMul_comm y x₀
    rw [hcomm] at h₂
    have hcleared :
        (a x₀) ^ 2 * F.left (formMul x y) =
          a x * a y * F.left (formMul x₀ x₀) := by
      calc
        (a x₀) ^ 2 * F.left (formMul x y) =
            a x₀ * (a x₀ * F.left (formMul x y)) := by ring
        _ = a x₀ * (a x * F.left (formMul x₀ y)) := by rw [h₁]
        _ = a x * (a x₀ * F.left (formMul x₀ y)) := by ring
        _ = a x * (a y * F.left (formMul x₀ x₀)) := by rw [h₂]
        _ = a x * a y * F.left (formMul x₀ x₀) := by ring
    dsimp [scale]
    field_simp [hx₀]
    nlinarith [hcleared]
  have hscale : scale ≠ 0 := by
    intro hs
    apply F.left_ne_zero
    apply quadraticFunctional_eq_zero_of_products F.left hspan₂
    intro x y
    simp [hleft x y, hs]
  refine ⟨⟨a, scale, hane, hscale, hleft, ?_⟩⟩
  intro x y z
  rw [hright x (formMul y z), hleft y z]
  ring

/-- The product-spanning hypotheses in
`purePowers_of_hankel_two_three_factor_of_spans` hold for ternary forms. -/
theorem purePowers_of_hankel_two_three_factor
    {D : Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3)}
    (F : RankOneLinearMapFactor D)
    (hHankel : IsHankelTwoThree D) :
    Nonempty (PurePowerTwoThreeFactor F) := by
  apply purePowers_of_hankel_two_three_factor_of_spans F hHankel
  · exact submoduleProduct_top_linears_eq_top
  · exact submoduleProduct_top_linear_quadratic_eq_top


end TernarySextic
