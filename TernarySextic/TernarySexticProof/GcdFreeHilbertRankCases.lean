import TernarySextic.TernarySexticProof.ApolarRankStratification
import TernarySextic.TernarySexticProof.SmallApolarGrowth

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Numerical bridges from catalecticant rank to the three flat apolar
Hilbert pairs.  The two explicitly displayed growth inequalities are the
remaining specialized Macaulay/Stanley input; all other hypotheses are
discharged here from first-order criticality, independence, and
gcd-freeness. -/

/-- Rank five in the gcd-free branch forces the flat `(5,5)` Hilbert pair
once the two middle-growth inequalities are available. -/
theorem residual_flat_hilbert_pair_55_of_rank_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 5)
    (hlow : 3 ≤ apolarHilbertValue
      (residualFunctional B p u) 2 4)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 5 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 5 := by
  have h1 :=
    residual_apolarHilbertValue_one_five_eq_three_of_rank_five hrank
  have hcases := small_residual_apolar_hilbert_cases_of_gcdFree
    hu hfocp hli hgcdFree h1 hlow hmono
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 5 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  rcases hcases with h33 | h44 | h55
  · omega
  · omega
  · exact h55

/-- Rank four in the gcd-free branch forces the flat complete-intersection
pair `(4,4)`. -/
theorem residual_flat_hilbert_pair_44_of_rank_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 4)
    (hlow : 3 ≤ apolarHilbertValue
      (residualFunctional B p u) 2 4)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 4 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 4 := by
  have h1 :=
    residual_apolarHilbertValue_one_five_eq_three_of_gcdFree_rank_four
      hu hfocp hgcdFree hrank
  have hcases := small_residual_apolar_hilbert_cases_of_gcdFree
    hu hfocp hli hgcdFree h1 hlow hmono
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 4 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  rcases hcases with h33 | h44 | h55
  · omega
  · exact h44
  · omega

/-- In the genuinely ternary rank-three branch the same classification
selects the flat `(3,3)` pair. -/
theorem residual_flat_hilbert_pair_33_of_h1_three_rank_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (hlow : 3 ≤ apolarHilbertValue
      (residualFunctional B p u) 2 4)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
  have hcases := small_residual_apolar_hilbert_cases_of_gcdFree
    hu hfocp hli hgcdFree h1 hlow hmono
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  rcases hcases with h33 | h44 | h55
  · exact h33
  · omega
  · omega

end TernarySextic
