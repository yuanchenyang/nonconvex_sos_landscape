import TernarySextic.TernarySexticProof.Catalecticant
import TernarySextic.TernarySexticProof.Reduction
import TernarySextic.TernarySexticProof.StructuralCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- A consumer-facing endpoint for one possible rank of the middle residual
catalecticant in the independent, gcd-free branch.  Keeping the analytic
hypotheses in this interface lets the individual algebraic branches use
either an interpolation presentation or a direct syzygy certificate. -/
def HasGcdFreeRankResolutionTheorem (rank : ℕ) : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = rank →
    residual p u = 0

/-- A rank branch may instead expose the projectively safe interpolation
presentation constructed by its apolar scheme or complete intersection. -/
def HasGcdFreeRankPresentationTheorem (rank : ℕ) : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = rank →
    Nonempty (GradedApolarInterpolationPresentation B p u)

/-- Projective interpolation immediately discharges the corresponding rank
branch through the negative SOS summand argument. -/
theorem gcdFreeRankResolution_of_gradedPresentation
    {rank : ℕ}
    (hpresentation : HasGcdFreeRankPresentationTheorem rank) :
    HasGcdFreeRankResolutionTheorem rank := by
  intro B p u hsymm hpos hp hu hsocp hli hfactor hrank
  letI : Fact B.toQuadraticMap.PosDef := ⟨hpos⟩
  exact residual_eq_zero_of_nonempty_gradedApolarInterpolationPresentation
    hu hp hsocp
    (hpresentation B p u hsymm hpos hp hu hsocp hli hfactor hrank)

/-- The middle catalecticant has rank from one through five whenever a
nonzero residual remains.  Thus five rank-specific algebraic resolutions
assemble to the gcd-free structural endpoint. -/
theorem gcdFreeResolution_of_rank_cases
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4)
    (h5 : HasGcdFreeRankResolutionTheorem 5) :
    HasGcdFreeResolutionTheorem := by
  intro B p u hsymm hpos hp hu hsocp hli hfactor
  letI : Fact B.toQuadraticMap.PosDef := ⟨hpos⟩
  by_contra hres
  obtain ⟨q, hq, hneg⟩ :=
    exists_negative_sos_summand_of_nonzero_residual
      (B := B) hu hp hsocp.1 hres
  rcases catalecticantMap_rank_cases_one_to_five
      hu hsocp.1 hli hq hneg with
    hrank | hrank | hrank | hrank | hrank
  · exact hres (h1 B p u hsymm hpos hp hu hsocp hli hfactor hrank)
  · exact hres (h2 B p u hsymm hpos hp hu hsocp hli hfactor hrank)
  · exact hres (h3 B p u hsymm hpos hp hu hsocp hli hfactor hrank)
  · exact hres (h4 B p u hsymm hpos hp hu hsocp hli hfactor hrank)
  · exact hres (h5 B p u hsymm hpos hp hu hsocp hli hfactor hrank)

/-- Final analytic assembly, parametrized only by the six algebraic branch
theorems that remain to be supplied: the common-factor branch and the five
possible positive ranks of the middle catalecticant. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_commonFactor_and_rank_cases
    (hcommon : HasCommonFactorResolutionTheorem)
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4)
    (h5 : HasGcdFreeRankResolutionTheorem 5) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_structural_cases
    hcommon (gcdFreeResolution_of_rank_cases h1 h2 h3 h4 h5)

end TernarySextic
