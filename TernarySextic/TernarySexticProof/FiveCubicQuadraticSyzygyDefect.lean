import TernarySextic.TernarySexticProof.FiveCubicLinearSyzygyPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

/-! # The exact quadratic-syzygy defect in five-cubic persistence

For five cubics with ten-dimensional linear shadow, a basis of the linear
syzygies has five rows.  Their linear prolongations form a subspace of the
quadratic syzygies.  The sufficient condition used previously required the
kernel of this prolongation map to have dimension at most one.  That is
stronger than persistence: extra relations among prolonged rows are harmless
when they are compensated by genuinely new quadratic syzygies.

This file packages that compensation exactly.  If `k` is the prolongation
kernel dimension and `δ` is the dimension of the quadratic-syzygy quotient
by the prolonged range, then the desired degree-five bound is equivalent to

`k ≤ δ + 1`.

Thus the remaining algebra is a finite matrix defect-balance statement, not
the stronger assertion `k ≤ 1`.
-/

/-- The five-row prolongation map with codomain restricted to the actual
quadratic-syzygy kernel. -/
def fiveLinearSyzygyProductMapToQuadraticKernel
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    (Fin 5 → Form 1) →ₗ[ℝ]
      LinearMap.ker (indexedFormMulMap (b := 2) u) :=
  (fiveLinearSyzygyProductMap u r).codRestrict
    (LinearMap.ker (indexedFormMulMap (b := 2) u))
    (fiveLinearSyzygyProductMap_mem_quadraticKernel u r)

@[simp] theorem fiveLinearSyzygyProductMapToQuadraticKernel_apply_coe
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 5 → Form 1) :
    ((fiveLinearSyzygyProductMapToQuadraticKernel u r s :
        LinearMap.ker (indexedFormMulMap (b := 2) u)) :
      Fin 5 → Form 2) = fiveLinearSyzygyProductMap u r s := rfl

theorem ker_fiveLinearSyzygyProductMapToQuadraticKernel
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    LinearMap.ker (fiveLinearSyzygyProductMapToQuadraticKernel u r) =
      LinearMap.ker (fiveLinearSyzygyProductMap u r) := by
  exact LinearMap.ker_codRestrict _ _ _

/-- The relative dimension of all quadratic syzygies over the prolonged
range.  It is written as a dimension difference to avoid introducing a
second quotient-space API; the inclusion theorem below guarantees that
this subtraction is exact. -/
def fiveCubicNewQuadraticSyzygyDefect
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) : ℕ :=
  Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) -
    Module.finrank ℝ
      (LinearMap.range (fiveLinearSyzygyProductMap u r))

/-- The defect plus the prolonged range is the full quadratic-syzygy
dimension. -/
theorem fiveCubicNewQuadraticSyzygyDefect_add_prolongedRange
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    fiveCubicNewQuadraticSyzygyDefect u r +
        Module.finrank ℝ
          (LinearMap.range (fiveLinearSyzygyProductMap u r)) =
      Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 2) u)) := by
  have hrangeLe : LinearMap.range (fiveLinearSyzygyProductMap u r) ≤
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
    rintro _ ⟨s, rfl⟩
    exact fiveLinearSyzygyProductMap_mem_quadraticKernel u r s
  have hdim : Module.finrank ℝ
        (LinearMap.range (fiveLinearSyzygyProductMap u r)) ≤
      Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 2) u)) :=
    Submodule.finrank_mono hrangeLe
  exact Nat.sub_add_cancel hdim

/-- Exact rank-nullity for the fifteen linear coefficients used to
prolong the five linear-syzygy rows. -/
theorem fiveCubicProlongedRange_add_prolongationKernel
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    Module.finrank ℝ
          (LinearMap.range (fiveLinearSyzygyProductMap u r)) +
        Module.finrank ℝ
          (LinearMap.ker (fiveLinearSyzygyProductMap u r)) = 15 := by
  have h := (fiveLinearSyzygyProductMap u r).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rwa [hdomain] at h

/-- The fourteen-dimensional quadratic-syzygy target is equivalent to the
precise balance between lost prolongations and genuinely new syzygies. -/
theorem fourteen_le_finrank_quadraticSyzygyKernel_iff_defectBalance
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    14 ≤ Module.finrank ℝ
          (LinearMap.ker (indexedFormMulMap (b := 2) u)) ↔
      Module.finrank ℝ
          (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤
        fiveCubicNewQuadraticSyzygyDefect u r + 1 := by
  have hdefect :=
    fiveCubicNewQuadraticSyzygyDefect_add_prolongedRange u r
  have hprolong :=
    fiveCubicProlongedRange_add_prolongationKernel u r
  omega

/-- The desired sixteen-dimensional product bound itself is equivalent to
the defect balance.  Unlike the earlier sufficient lemma, this loses no
quadratic syzygies outside the prolonged range. -/
theorem finrank_fiveCubics_quadraticShadow_le_sixteen_iff_defectBalance
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    Module.finrank ℝ
          (LinearMap.range (indexedFormMulMap (b := 2) u)) ≤ 16 ↔
      Module.finrank ℝ
          (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤
        fiveCubicNewQuadraticSyzygyDefect u r + 1 := by
  have hdim :=
    (indexedFormMulMap (b := 2) u).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain] at hdim
  rw [← fourteen_le_finrank_quadraticSyzygyKernel_iff_defectBalance u r]
  omega

/-- The exact finite matrix statement for gcd-free five-cubic persistence.
It permits a larger prolongation kernel precisely to the extent measured by
new quadratic syzygies. -/
def HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance : Prop :=
  ∀ (u : Fin 5 → Form 3),
    LinearIndependent ℝ u →
    ¬ CubicSubspaceHasCommonLinearFactor
      (Submodule.span ℝ (Set.range u)) →
    Module.finrank ℝ
        (LinearMap.range (indexedFormMulMap (b := 1) u)) = 10 →
    ∀ r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u),
      LinearIndependent ℝ r →
      Module.finrank ℝ
          (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤
        fiveCubicNewQuadraticSyzygyDefect u r + 1

/-- The exact defect-balance statement implies ordinary five-cubic
persistence. -/
theorem hasGcdFreeFiveCubicShadowTenPersistence_of_quadraticSyzygyDefectBalance
    (hbalance : HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance) :
    HasGcdFreeFiveCubicShadowTenPersistence := by
  intro L hL hnoCommon hshadow
  obtain ⟨ub, hub⟩ :=
    exists_linearIndependent_of_le_finrank (show 5 ≤ Module.finrank ℝ L by
      omega)
  let u : Fin 5 → Form 3 := fun i ↦ (ub i).1
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcL : ∑ j : Fin 5, c j • ub j = 0 := by
      apply Subtype.ext
      simpa [u] using hc
    exact (Fintype.linearIndependent_iff (R := ℝ) (v := ub)).mp
      hub c hcL i
  have hspan : Submodule.span ℝ (Set.range u) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (ub i).2
    · rw [finrank_span_eq_card hu]
      exact hL.symm
  have hrangeOne : LinearMap.range (indexedFormMulMap (b := 1) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hlinearKer : Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) = 5 := by
    have hdim :=
      (indexedFormMulMap (b := 1) u).finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
      rw [Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    rw [hdomain, hrangeOne, hshadow] at hdim
    omega
  obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank
    (show 5 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) by omega)
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 1) u)) = 10 := by
    rw [hrangeOne]
    exact hshadow
  have hdefect := hbalance u hu (by simpa [hspan] using hnoCommon)
    hrangeDim r hr
  have hbound :=
    (finrank_fiveCubics_quadraticShadow_le_sixteen_iff_defectBalance
      u r).mpr hdefect
  rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  change Module.finrank ℝ
      ((Submodule.pi Set.univ (fun _ : Fin 5 ↦
        (⊤ : Submodule ℝ (Form 2)))).map
          (indexedFormMulMap (b := 2) u)) ≤ 16
  rw [Submodule.pi_top, Submodule.map_top]
  exact hbound

/-- Conversely, ordinary persistence supplies the defect balance for every
choice of a displayed linear-syzygy basis. -/
theorem quadraticSyzygyDefectBalance_of_hasGcdFreeFiveCubicShadowTenPersistence
    (hpersist : HasGcdFreeFiveCubicShadowTenPersistence) :
    HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance := by
  intro u hu hnoCommon hshadow r _hr
  let L := Submodule.span ℝ (Set.range u)
  have hL : Module.finrank ℝ L = 5 := by
    dsimp only [L]
    rw [finrank_span_eq_card hu]
    simp
  have hrangeOne : LinearMap.range (indexedFormMulMap (b := 1) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    dsimp only [L]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hLshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10 := by
    rw [← hrangeOne]
    exact hshadow
  have hproduct := hpersist L hL hnoCommon hLshadow
  have hrangeTwo : LinearMap.range (indexedFormMulMap (b := 2) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [L]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  apply
    (finrank_fiveCubics_quadraticShadow_le_sixteen_iff_defectBalance
      u r).mp
  rw [hrangeTwo]
  exact hproduct

/-- Five-cubic persistence is exactly the finite quadratic-syzygy defect
balance. -/
theorem hasGcdFreeFiveCubicShadowTenPersistence_iff_quadraticSyzygyDefectBalance :
    HasGcdFreeFiveCubicShadowTenPersistence ↔
      HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance := by
  exact ⟨
    quadraticSyzygyDefectBalance_of_hasGcdFreeFiveCubicShadowTenPersistence,
    hasGcdFreeFiveCubicShadowTenPersistence_of_quadraticSyzygyDefectBalance⟩

/-- The old one-dimensional prolongation-kernel condition implies the exact
balance, since the new-syzygy defect is nonnegative. -/
theorem quadraticSyzygyDefectBalance_of_linearSyzygyProlongKernelOne
    (hsecond : HasGcdFreeFiveCubicLinearSyzygyProlongKernelOne) :
    HasGcdFreeFiveCubicQuadraticSyzygyDefectBalance := by
  apply
    quadraticSyzygyDefectBalance_of_hasGcdFreeFiveCubicShadowTenPersistence
  exact
    hasGcdFreeFiveCubicShadowTenPersistence_of_linearSyzygyProlongKernelOne
      hsecond

end TernarySextic
