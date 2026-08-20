import TernarySextic.TernarySexticProof.Catalecticant
import TernarySextic.TernarySexticProof.BinaryApolarCI
import TernarySextic.TernarySexticProof.EssentialRankBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Elementary numerical stratification by the first and middle apolar
Hilbert values.  These lemmas isolate the three possible essential-variable
dimensions before the binary and genuinely ternary branches diverge. -/

/-- The first apolar Hilbert value is at most the dimension of ternary
linear forms. -/
theorem apolarHilbertValue_one_five_le_three
    (lambda : ApolarFunctional) :
    apolarHilbertValue lambda 1 5 ≤ 3 := by
  have hle := LinearMap.finrank_range_le (apolarPairingAt lambda 1 5)
  simpa [apolarHilbertValue, finrank_form_one] using hle

/-- Vanishing first apolar rank forces vanishing middle apolar rank.  This
is most conveniently seen through essential variables: a zero-dimensional
essential linear space has no cubic products. -/
theorem apolarHilbertValue_three_three_eq_zero_of_one_five_eq_zero
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 0) :
    apolarHilbertValue lambda 3 3 = 0 := by
  have hEfin : Module.finrank ℝ (essentialLinearSpace lambda) = 0 := by
    rw [finrank_essentialLinearSpace, h1]
  have hEbot : essentialLinearSpace lambda = ⊥ :=
    Submodule.finrank_eq_zero.mp hEfin
  have hle := apolarHilbertValue_three_three_le_essentialCubics lambda
  rw [essentialCubics, binaryCubics, hEbot,
    submoduleProduct_bot_left] at hle
  have hzero : apolarHilbertValue lambda 3 3 ≤ 0 := by
    simpa using hle
  omega

/-- A positive middle apolar rank therefore leaves exactly one, two, or
three essential linear variables. -/
theorem apolarHilbertValue_one_five_cases_of_three_three_pos
    (lambda : ApolarFunctional)
    (h3pos : 0 < apolarHilbertValue lambda 3 3) :
    apolarHilbertValue lambda 1 5 = 1 ∨
      apolarHilbertValue lambda 1 5 = 2 ∨
      apolarHilbertValue lambda 1 5 = 3 := by
  have h1le := apolarHilbertValue_one_five_le_three lambda
  have h1ne : apolarHilbertValue lambda 1 5 ≠ 0 := by
    intro h1
    have h3 :=
      apolarHilbertValue_three_three_eq_zero_of_one_five_eq_zero lambda h1
    omega
  omega

/-- Middle rank greater than one excludes the one-essential-variable
branch. -/
theorem apolarHilbertValue_one_five_eq_two_or_three_of_three_three_gt_one
    (lambda : ApolarFunctional)
    (h3 : 1 < apolarHilbertValue lambda 3 3) :
    apolarHilbertValue lambda 1 5 = 2 ∨
      apolarHilbertValue lambda 1 5 = 3 := by
  rcases apolarHilbertValue_one_five_cases_of_three_three_pos lambda
      (by omega) with h1 | h1 | h1
  · have hle :=
      apolarHilbertValue_three_three_le_one_of_hilbert_one_eq_one
        lambda h1
    omega
  · exact Or.inl h1
  · exact Or.inr h1

/-- Middle rank five forces all three essential variables. -/
theorem apolarHilbertValue_one_five_eq_three_of_three_three_gt_four
    (lambda : ApolarFunctional)
    (h3 : 4 < apolarHilbertValue lambda 3 3) :
    apolarHilbertValue lambda 1 5 = 3 := by
  rcases
      apolarHilbertValue_one_five_eq_two_or_three_of_three_three_gt_one
        lambda (by omega) with h1 | h1
  · have hle :=
      apolarHilbertValue_three_three_le_four_of_hilbert_one_eq_two
        lambda h1
    omega
  · exact h1

/-- For a residual functional, the middle Hilbert value is exactly the
rank of the residual catalecticant used by the analytic case split. -/
theorem residual_apolarHilbertValue_three_three_eq_catalecticantRank
    (B : DotForm) (p : Poly) (u : RankFiveVec) :
    apolarHilbertValue (residualFunctional B p u) 3 3 =
      Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) := by
  rw [apolarHilbertValue_eq_finrank_range,
    catalecticantMap_eq_apolarPairingAt]
  rfl

/-- Any positive residual catalecticant branch has essential dimension one,
two, or three. -/
theorem residual_apolarHilbertValue_one_five_cases_of_rank_pos
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : 0 < Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u))) :
    apolarHilbertValue (residualFunctional B p u) 1 5 = 1 ∨
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 ∨
      apolarHilbertValue (residualFunctional B p u) 1 5 = 3 := by
  apply apolarHilbertValue_one_five_cases_of_three_three_pos
  rwa [residual_apolarHilbertValue_three_three_eq_catalecticantRank]

/-- Residual catalecticant ranks two through five exclude a
one-essential-variable residual. -/
theorem residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : 1 < Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u))) :
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 ∨
      apolarHilbertValue (residualFunctional B p u) 1 5 = 3 := by
  apply apolarHilbertValue_one_five_eq_two_or_three_of_three_three_gt_one
  rwa [residual_apolarHilbertValue_three_three_eq_catalecticantRank]

/-- The rank-five residual branch is necessarily genuinely ternary. -/
theorem residual_apolarHilbertValue_one_five_eq_three_of_rank_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 5) :
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 := by
  apply apolarHilbertValue_one_five_eq_three_of_three_three_gt_four
  rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
    hrank]
  omega

/-- Gcd-freeness also makes the rank-four residual genuinely ternary: the
only competing binary branch has a common linear factor. -/
theorem residual_apolarHilbertValue_one_five_eq_three_of_gcdFree_rank_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 4) :
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 := by
  rcases
      residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
        (B := B) (p := p) (u := u) (by omega) with h1 | h1
  · exact (false_of_gcdFree_h1_two_rank_four
      hu hfocp hgcdFree h1 hrank).elim
  · exact h1

end TernarySextic
