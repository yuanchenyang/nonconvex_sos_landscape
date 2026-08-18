import TernarySextic.TernarySexticProof.CommonFactor

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- Consumer-facing endpoint for the independent, gcd-free factor branch. -/
def HasGcdFreeResolutionTheorem : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    residual p u = 0

theorem relationPolyLin_injective_of_linearIndependent
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) :
    Function.Injective (relationPolyLin u) := by
  intro c d hcd
  apply funext
  intro i
  apply sub_eq_zero.mp
  have hmap : relationPolyLin u (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  have hsum : ∑ j : Fin 5, (c - d) j • u j = 0 := by
    simpa [relationPolyLin, relationPoly] using hmap
  exact Fintype.linearIndependent_iff.mp hu (c - d) hsum i

theorem linearIndependent_of_relationPolyLin_ker_eq_bot
    {u : RankFiveVec}
    (hker : LinearMap.ker (relationPolyLin u) = ⊥) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmap : relationPolyLin u c = 0 := by
    simpa [relationPolyLin, relationPoly] using hc
  have hcKer : c ∈ LinearMap.ker (relationPolyLin u) := hmap
  rw [hker] at hcKer
  have hcZero : c = 0 := by simpa using hcKer
  simp [hcZero]

theorem relationPolyLin_ker_ne_bot_of_not_linearIndependent
    {u : RankFiveVec} (hu : ¬ LinearIndependent ℝ u) :
    LinearMap.ker (relationPolyLin u) ≠ ⊥ := by
  intro hker
  exact hu (linearIndependent_of_relationPolyLin_ker_eq_bot hker)

/-- The analytic dependent-factor branch and the two structural independent
branches assemble to the public no-spurious-SOCP statement. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_structural_cases
    (hcommon : HasCommonFactorResolutionTheorem)
    (hgcdFree : HasGcdFreeResolutionTheorem) :
    TernarySexticRankFiveNoSpuriousSOCP := by
  intro B p u hsymm hpos hp hu hsocp
  letI : Fact B.toQuadraticMap.PosDef := ⟨hpos⟩
  by_cases hli : LinearIndependent ℝ u
  · by_cases hfactor : FactorCubicsHaveCommonLinearFactor u
    · exact hcommon B p u hsymm hpos hp hu hsocp hfactor
    · exact hgcdFree B p u hsymm hpos hp hu hsocp hli hfactor
  · exact residual_eq_zero_of_relationPolyLin_ker_ne_bot
      (B := B) hu hp hsocp
      (relationPolyLin_ker_ne_bot_of_not_linearIndependent hli)

end TernarySextic
