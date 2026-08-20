import TernarySextic.TernarySexticProof.GcdFreeHilbertRankCases
import TernarySextic.TernarySexticProof.GcdFreeApolar55
import TernarySextic.TernarySexticProof.BinaryFlatLefschetz
import TernarySextic.TernarySexticProof.FlatLefschetz33
import TernarySextic.TernarySexticProof.FlatLefschetz44Common

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Rankwise construction of flat Lefschetz forms, after the numerical
Hilbert classification. -/

theorem exists_residual_flatLefschetzForm_of_rank_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 2)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  let lambda := residualFunctional B p u
  have hpair := residual_flat_hilbert_pair_22_of_rank_two hrank hmono
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact exists_binary_flatLefschetzForm_of_h1_two_h3_two
      lambda h1 hpair.2
  · have hlow :=
      three_le_apolarHilbertValue_two_four_of_one_five_eq_three
        lambda h1
    have h2 : apolarHilbertValue lambda 2 4 = 2 := by
      simpa [lambda] using hpair.1
    omega

theorem exists_residual_flatLefschetzForm_of_rank_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  let lambda := residualFunctional B p u
  have hpair := residual_flat_hilbert_pair_33_of_rank_three
    hu hfocp hli hgcdFree hrank hmono
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact exists_binary_flatLefschetzForm_of_h1_two_h3_three
      lambda h1 hpair.2
  · exact exists_flatLefschetzForm_33 lambda h1 hpair.1 hpair.2

theorem exists_residual_flatLefschetzForm_of_rank_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 4)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  let lambda := residualFunctional B p u
  obtain ⟨h2, h3⟩ := residual_flat_hilbert_pair_44_of_rank_four
    hu hfocp hli hgcdFree hrank hmono
  exact exists_flatLefschetzForm_44_of_no_cubicCommonFactor
    lambda h2 h3
    (no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree)

theorem exists_residual_flatLefschetzForm_of_rank_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 5)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  let lambda := residualFunctional B p u
  obtain ⟨h2, h3⟩ := residual_flat_hilbert_pair_55_of_rank_five
    hu hfocp hli hgcdFree hrank hmono
  exact exists_flatLefschetzForm_55 lambda h2 h3
    (no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree)

end TernarySextic
