import TernarySextic.TernarySexticProof.FiveCubicQuadraticSocleBound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

/-! # The exact socle bridge for five-cubic persistence

Write `k` for the kernel dimension of the five-row linear-syzygy
prolongation, and `δ` for the dimension of quadratic syzygies not supplied by
that prolongation.  The Hilbert--Burch bridge suggested by the quadratic
socle is

`k ≤ δ + dim C(L)`.

The arithmetic theorem below records an important audit: this inequality is
equivalent to the product bound `dim(L * S₂) ≤ 15 + dim C(L)`.  Thus the
bridge is not independent progress merely by being phrased homologically.  A
proof still has to construct the genuine complex or injection that accounts
for the `δ` new quadratic syzygies.
-/

/-- The basis-level socle/defect bridge. -/
def FiveCubicQuadraticSyzygySocleBridgeAt
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) : Prop :=
  Module.finrank ℝ
      (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤
    fiveCubicNewQuadraticSyzygyDefect u r +
      Module.finrank ℝ
        (cubicSpaceQuadraticSocle
          (Submodule.span ℝ (Set.range u)))

/-- Rank-nullity identifies the socle/defect bridge exactly with the
socle-corrected quadratic-shadow bound. -/
theorem fiveCubicQuadraticSyzygySocleBridgeAt_iff_shadowBound
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    FiveCubicQuadraticSyzygySocleBridgeAt u r ↔
      Module.finrank ℝ
          (LinearMap.range (indexedFormMulMap (b := 2) u)) ≤
        15 + Module.finrank ℝ
          (cubicSpaceQuadraticSocle
            (Submodule.span ℝ (Set.range u))) := by
  unfold FiveCubicQuadraticSyzygySocleBridgeAt
  have hdefect :=
    fiveCubicNewQuadraticSyzygyDefect_add_prolongedRange u r
  have hprolong :=
    fiveCubicProlongedRange_add_prolongationKernel u r
  have hquadratic :=
    (indexedFormMulMap (b := 2) u).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain] at hquadratic
  omega

/-- The gcd-free five-cubic Hilbert--Burch statement remaining after the
quadratic-socle bound. -/
def HasGcdFreeFiveCubicQuadraticSyzygySocleBridge : Prop :=
  ∀ (u : Fin 5 → Form 3),
    LinearIndependent ℝ u →
    ¬ CubicSubspaceHasCommonLinearFactor
      (Submodule.span ℝ (Set.range u)) →
    Module.finrank ℝ
        (LinearMap.range (indexedFormMulMap (b := 1) u)) = 10 →
    ∀ r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u),
      LinearIndependent ℝ r →
      FiveCubicQuadraticSyzygySocleBridgeAt u r

/-- The socle bridge implies the exact quadratic-syzygy defect balance.
The only geometric input is that the quadratic socle of a gcd-free
five-plane has dimension at most one. -/
theorem quadraticSyzygyDefectBalance_of_quadraticSyzygySocleBridge
    (hbridge : HasGcdFreeFiveCubicQuadraticSyzygySocleBridge) :
    HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance := by
  intro u hu hnoCommon hshadow r hr
  have hspanDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range u)) = 5 := by
    rw [finrank_span_eq_card hu]
    simp
  have hsocle : Module.finrank ℝ
      (cubicSpaceQuadraticSocle
        (Submodule.span ℝ (Set.range u))) ≤ 1 :=
    finrank_cubicSpaceQuadraticSocle_le_one_of_noCommonLinearFactor
      (Submodule.span ℝ (Set.range u)) hspanDim hnoCommon
  have h := hbridge u hu hnoCommon hshadow r hr
  unfold FiveCubicQuadraticSyzygySocleBridgeAt at h
  omega

/-- Consequently the sole socle/defect bridge closes the specialized
five-cubic shadow-ten persistence statement. -/
theorem hasGcdFreeFiveCubicShadowTenPersistence_of_quadraticSyzygySocleBridge
    (hbridge : HasGcdFreeFiveCubicQuadraticSyzygySocleBridge) :
    HasGcdFreeFiveCubicShadowTenPersistence :=
  hasGcdFreeFiveCubicShadowTenPersistence_of_quadraticSyzygyDefectBalance
    (quadraticSyzygyDefectBalance_of_quadraticSyzygySocleBridge hbridge)

end TernarySextic
