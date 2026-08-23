import TernarySextic.TernarySexticProof.FiveCubicQuotientKoszulStrand
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowElevenBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Five cubics with eleven-dimensional linear shadow

The linear-syzygy space now has dimension four.  Its twelve linear
prolongations prove the desired quadratic shadow bound exactly when every
relation lost among those prolongations is compensated by a genuinely new
quadratic syzygy.  The first part of this file records that lossless defect
balance.  The quotient-coordinate Koszul strand then closes the entire
zero-quadratic-socle branch; only the one-dimensional socle compensation is
left as a geometric construction.
-/

/-- Coordinatewise products of four displayed linear-syzygy rows. -/
def fourLinearSyzygyProductMap
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    (Fin 4 → Form 1) →ₗ[ℝ] (Fin 5 → Form 2) where
  toFun s i := ∑ j : Fin 4, formMul ((r j).1 i) (s j)
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, formMul_add_right]
    rw [← Finset.sum_add_distrib]
  map_smul' c s := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, formMul_smul_right]
    rw [← Finset.smul_sum]

@[simp] theorem fourLinearSyzygyProductMap_apply
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 4 → Form 1) (i : Fin 5) :
    fourLinearSyzygyProductMap u r s i =
      ∑ j : Fin 4, formMul ((r j).1 i) (s j) := rfl

theorem fourLinearSyzygyProductMap_mem_quadraticKernel
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 4 → Form 1) :
    fourLinearSyzygyProductMap u r s ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp only [indexedFormMulMap_apply, fourLinearSyzygyProductMap_apply,
    Submodule.coe_sum, formMul_val, Submodule.coe_zero]
  calc
    ∑ i : Fin 5, (u i).1 * ∑ j : Fin 4, ((r j).1 i).1 * (s j).1 =
        ∑ j : Fin 4, (∑ i : Fin 5, (u i).1 * ((r j).1 i).1) *
          (s j).1 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _hj
      have hj := congrArg Subtype.val (LinearMap.mem_ker.mp (r j).2)
      simp only [indexedFormMulMap_apply, Submodule.coe_sum, formMul_val,
        Submodule.coe_zero] at hj
      rw [hj, zero_mul]

/-- Quadratic syzygies not supplied by the four-row prolongation. -/
def fiveCubicShadowElevenNewQuadraticSyzygyDefect
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u)) : ℕ :=
  Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) -
    Module.finrank ℝ
      (LinearMap.range (fourLinearSyzygyProductMap u r))

theorem fiveCubicShadowEleven_defect_add_prolongedRange
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    fiveCubicShadowElevenNewQuadraticSyzygyDefect u r +
        Module.finrank ℝ
          (LinearMap.range (fourLinearSyzygyProductMap u r)) =
      Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 2) u)) := by
  have hrangeLe : LinearMap.range (fourLinearSyzygyProductMap u r) ≤
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
    rintro _ ⟨s, rfl⟩
    exact fourLinearSyzygyProductMap_mem_quadraticKernel u r s
  exact Nat.sub_add_cancel (Submodule.finrank_mono hrangeLe)

theorem fourCubicProlongedRange_add_prolongationKernel
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    Module.finrank ℝ
          (LinearMap.range (fourLinearSyzygyProductMap u r)) +
        Module.finrank ℝ
          (LinearMap.ker (fourLinearSyzygyProductMap u r)) = 12 := by
  have h := (fourLinearSyzygyProductMap u r).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 4 → Form 1) = 12 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rwa [hdomain] at h

/-- Exact four-row defect balance: `18` is equivalent to `k ≤ δ`. -/
theorem finrank_fiveCubics_quadraticShadow_le_eighteen_iff_defectBalance
    (u : Fin 5 → Form 3)
    (r : Fin 4 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    Module.finrank ℝ
          (LinearMap.range (indexedFormMulMap (b := 2) u)) ≤ 18 ↔
      Module.finrank ℝ
          (LinearMap.ker (fourLinearSyzygyProductMap u r)) ≤
        fiveCubicShadowElevenNewQuadraticSyzygyDefect u r := by
  have hquad :=
    (indexedFormMulMap (b := 2) u).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain] at hquad
  have hdefect := fiveCubicShadowEleven_defect_add_prolongedRange u r
  have hprolong := fourCubicProlongedRange_add_prolongationKernel u r
  omega

/-- The quartic quotient term has dimension twelve at shadow eleven. -/
theorem finrank_fiveCubicQuotientKoszul_quarticTerm_of_shadow_eleven
    (L : Submodule ℝ (Form 3))
    (hshadow : Module.finrank ℝ (fiveCubicQuarticIdeal L) = 11) :
    Module.finrank ℝ
      ((Fin 3 → Form 4) ⧸ (fiveQuarticPiIdeal L)) = 12 := by
  have hquot := (fiveCubicQuarticIdeal L).finrank_quotient_add_finrank
  have hLquot : Module.finrank ℝ
      (Form 4 ⧸ (fiveCubicQuarticIdeal L)) = 4 := by
    rw [finrank_form_four, hshadow] at hquot
    omega
  have hpi := LinearEquiv.finrank_eq
    (Submodule.quotientPi
      (fun _ : Fin 3 ↦ fiveCubicQuarticIdeal L))
  rw [Module.finrank_pi_fintype, hLquot] at hpi
  simpa [fiveQuarticPiIdeal] using hpi

/-- Numerical Koszul budget with dimensions `6 → 15 → 12`. -/
theorem three_le_finrank_range_of_shadowEleven_koszul_strand
    {C₃ C₂ C₁ C₀ : Type*}
    [AddCommGroup C₃] [Module ℝ C₃] [FiniteDimensional ℝ C₃]
    [AddCommGroup C₂] [Module ℝ C₂] [FiniteDimensional ℝ C₂]
    [AddCommGroup C₁] [Module ℝ C₁] [FiniteDimensional ℝ C₁]
    [AddCommGroup C₀] [Module ℝ C₀]
    (d₃ : C₃ →ₗ[ℝ] C₂) (d₂ : C₂ →ₗ[ℝ] C₁)
    (d₁ : C₁ →ₗ[ℝ] C₀)
    (hC₃ : Module.finrank ℝ C₃ = 6)
    (hC₂ : Module.finrank ℝ C₂ = 15)
    (hC₁ : Module.finrank ℝ C₁ = 12)
    (hker₃ : LinearMap.ker d₃ = ⊥)
    (hcomplex : LinearMap.range d₃ ≤ LinearMap.ker d₂)
    (hexact : LinearMap.range d₂ = LinearMap.ker d₁) :
    3 ≤ Module.finrank ℝ (LinearMap.range d₁) := by
  have hd₃ := d₃.finrank_range_add_finrank_ker
  have hrange₃ : Module.finrank ℝ (LinearMap.range d₃) = 6 := by
    rw [hker₃, finrank_bot] at hd₃
    omega
  have hker₂ : 6 ≤ Module.finrank ℝ (LinearMap.ker d₂) := by
    rw [← hrange₃]
    exact Submodule.finrank_mono hcomplex
  have hd₂ := d₂.finrank_range_add_finrank_ker
  have hrange₂ : Module.finrank ℝ (LinearMap.range d₂) ≤ 9 := by
    omega
  have hker₁ : Module.finrank ℝ (LinearMap.ker d₁) ≤ 9 := by
    rw [← hexact]
    exact hrange₂
  have hd₁ := d₁.finrank_range_add_finrank_ker
  omega

/-- Shadow-eleven weak persistence is unconditional when the quadratic
socle vanishes. -/
theorem finrank_fiveCubic_quadraticShadow_le_eighteen_of_socle_eq_bot
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11)
    (hsocle : cubicSpaceQuadraticSocle L = ⊥) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 18 := by
  have hrange : 3 ≤ Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) := by
    apply three_le_finrank_range_of_shadowEleven_koszul_strand
      (fiveCubicQuotientKoszulD3 L)
      (fiveCubicQuotientKoszulD2 L)
      (fiveCubicQuotientKoszulD1 L)
    · exact finrank_form_two
    · exact finrank_fiveCubicQuotientKoszul_cubicTerm L hL
    · apply finrank_fiveCubicQuotientKoszul_quarticTerm_of_shadow_eleven
      exact hshadow
    · rw [fiveCubicQuotientKoszul_ker_d3_eq_quadraticSocle]
      exact hsocle
    · exact fiveCubicQuotientKoszul_range_d3_le_ker_d2 L
    · exact fiveCubicQuotientKoszul_range_d2_eq_ker_d1 L
  have hrangeLe : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) ≤
      Module.finrank ℝ (Form 5 ⧸ fiveCubicQuinticIdeal L) :=
    (LinearMap.range (fiveCubicQuotientKoszulD1 L)).finrank_le
  have hdim := (fiveCubicQuinticIdeal L).finrank_quotient_add_finrank
  rw [finrank_form_five] at hdim
  change Module.finrank ℝ (fiveCubicQuinticIdeal L) ≤ 18
  omega

/-- The exact remaining homological construction.  A nonzero quadratic
socle class must create one middle Koszul-homology class in the same strand;
equivalently, the inclusion of scalar boundaries in cross cycles is strict. -/
def HasGcdFreeFiveCubicShadowElevenSocleMiddleGain : Prop :=
  ∀ L : Submodule ℝ (Form 3),
    Module.finrank ℝ L = 5 →
    ¬ CubicSubspaceHasCommonLinearFactor L →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11 →
    cubicSpaceQuadraticSocle L ≠ ⊥ →
    LinearMap.range (fiveCubicQuotientKoszulD3 L) <
      LinearMap.ker (fiveCubicQuotientKoszulD2 L)

/-- One strict middle-homology direction compensates exactly for the
possible one-dimensional quadratic socle. -/
theorem finrank_fiveCubic_quadraticShadow_le_eighteen_of_middleGain
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11)
    (hgain : LinearMap.range (fiveCubicQuotientKoszulD3 L) <
      LinearMap.ker (fiveCubicQuotientKoszulD2 L)) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 18 := by
  have hsocle : Module.finrank ℝ (cubicSpaceQuadraticSocle L) ≤ 1 :=
    finrank_cubicSpaceQuadraticSocle_le_one_of_noCommonLinearFactor
      L hL hnoCommon
  have hd₃ := (fiveCubicQuotientKoszulD3 L).finrank_range_add_finrank_ker
  rw [fiveCubicQuotientKoszul_ker_d3_eq_quadraticSocle] at hd₃
  have hrange₃ : 5 ≤ Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD3 L)) := by
    rw [finrank_form_two] at hd₃
    omega
  have hstrictDim : Module.finrank ℝ
        (LinearMap.range (fiveCubicQuotientKoszulD3 L)) <
      Module.finrank ℝ
        (LinearMap.ker (fiveCubicQuotientKoszulD2 L)) :=
    Submodule.finrank_lt_finrank_of_lt hgain
  have hker₂ : 6 ≤ Module.finrank ℝ
      (LinearMap.ker (fiveCubicQuotientKoszulD2 L)) := by
    omega
  have hd₂ := (fiveCubicQuotientKoszulD2 L).finrank_range_add_finrank_ker
  have hC₂ : Module.finrank ℝ
      ((Fin 3 → Form 3) ⧸ fiveCubicPiIdeal L) = 15 :=
    finrank_fiveCubicQuotientKoszul_cubicTerm L hL
  rw [hC₂] at hd₂
  have hrange₂ : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD2 L)) ≤ 9 := by
    omega
  have hker₁ : Module.finrank ℝ
      (LinearMap.ker (fiveCubicQuotientKoszulD1 L)) ≤ 9 := by
    rw [← fiveCubicQuotientKoszul_range_d2_eq_ker_d1 L]
    exact hrange₂
  have hd₁ := (fiveCubicQuotientKoszulD1 L).finrank_range_add_finrank_ker
  have hC₁ : Module.finrank ℝ
      ((Fin 3 → Form 4) ⧸ fiveQuarticPiIdeal L) = 12 :=
    finrank_fiveCubicQuotientKoszul_quarticTerm_of_shadow_eleven L hshadow
  rw [hC₁] at hd₁
  have hrange₁ : 3 ≤ Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) := by
    omega
  have hrangeLe : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) ≤
      Module.finrank ℝ (Form 5 ⧸ fiveCubicQuinticIdeal L) :=
    (LinearMap.range (fiveCubicQuotientKoszulD1 L)).finrank_le
  have hdim := (fiveCubicQuinticIdeal L).finrank_quotient_add_finrank
  rw [finrank_form_five] at hdim
  change Module.finrank ℝ (fiveCubicQuinticIdeal L) ≤ 18
  omega

/-- The strict socle-middle gain is exactly the remaining ingredient for
the packaged generic weak-persistence predicate. -/
theorem hasGcdFreeFiveCubicShadowElevenWeakPersistence_of_socleMiddleGain
    (hgain : HasGcdFreeFiveCubicShadowElevenSocleMiddleGain) :
    HasGcdFreeFiveCubicShadowElevenWeakPersistence := by
  intro L hL hnoCommon hshadow
  by_cases hsocle : cubicSpaceQuadraticSocle L = ⊥
  · exact finrank_fiveCubic_quadraticShadow_le_eighteen_of_socle_eq_bot
      L hL hshadow hsocle
  · exact finrank_fiveCubic_quadraticShadow_le_eighteen_of_middleGain
      L hL hnoCommon hshadow
      (hgain L hL hnoCommon hshadow hsocle)

end TernarySextic
