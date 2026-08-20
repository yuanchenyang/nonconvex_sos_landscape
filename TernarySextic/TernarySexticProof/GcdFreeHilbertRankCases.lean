import TernarySextic.TernarySexticProof.ApolarRankStratification
import TernarySextic.TernarySexticProof.BinaryApolarGrowth
import TernarySextic.TernarySexticProof.SmallApolarGrowth

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Numerical bridges from catalecticant rank to the three flat apolar
Hilbert pairs.  Middle Hilbert monotonicity is the remaining specialized
Macaulay/Stanley input; the lower bound and all other hypotheses are
discharged here from first-order criticality, independence, and
gcd-freeness. -/

/-- Rank two has the binary flat Hilbert pair `(2,2)`.  The only competing
genuinely ternary essential-variable branch contradicts middle Hilbert
monotonicity and the unconditional lower bound `h₂ ≥ 3`. -/
theorem residual_flat_hilbert_pair_22_of_rank_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 2)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 2 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 2 := by
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact residual_binary_flat_hilbert_pair_22_of_rank_two h1 hrank
  · have hlow :=
      three_le_apolarHilbertValue_two_four_of_one_five_eq_three
        (residualFunctional B p u) h1
    have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 2 := by
      rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
        hrank]
    omega

/-- Rank five in the gcd-free branch forces the flat `(5,5)` Hilbert pair
once the two middle-growth inequalities are available. -/
theorem residual_flat_hilbert_pair_55_of_rank_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 5)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 5 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 5 := by
  have h1 :=
    residual_apolarHilbertValue_one_five_eq_three_of_rank_five hrank
  have hlow :=
    three_le_apolarHilbertValue_two_four_of_one_five_eq_three
      (residualFunctional B p u) h1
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
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 4 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 4 := by
  have h1 :=
    residual_apolarHilbertValue_one_five_eq_three_of_gcdFree_rank_four
      hu hfocp hgcdFree hrank
  have hlow :=
    three_le_apolarHilbertValue_two_four_of_one_five_eq_three
      (residualFunctional B p u) h1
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
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
  have hlow :=
    three_le_apolarHilbertValue_two_four_of_one_five_eq_three
      (residualFunctional B p u) h1
  have hcases := small_residual_apolar_hilbert_cases_of_gcdFree
    hu hfocp hli hgcdFree h1 hlow hmono
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  rcases hcases with h33 | h44 | h55
  · exact h33
  · omega
  · omega

/-- Rank three is flat in both possible essential-variable branches.  The
binary branch is the codimension-two complete-intersection calculation;
the genuinely ternary branch is selected by the small Hilbert
classification. -/
theorem residual_flat_hilbert_pair_33_of_rank_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 3 := by
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact residual_binary_flat_hilbert_pair_33_of_rank_three h1 hrank
  · exact residual_flat_hilbert_pair_33_of_h1_three_rank_three
      hu hfocp hli hgcdFree h1 hrank hmono

end TernarySextic
