import TernarySextic.TernarySexticProof.BinaryFlat22RhoOneSurjective
import TernarySextic.TernarySexticProof.FlatUniversalFiniteSpan
import TernarySextic.TernarySexticProof.ProjectiveLinearCoordinates
import TernarySextic.TernarySexticProof.QuadraticTriples

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Linear representatives in the essential flat `(3,3)` algebra -/

/-- In Hilbert pair `(3,3)` with essential dimension three, multiplication
by the flat form from degree one to degree two is onto. -/
theorem flatLinearProductMap_surjective_of_hilbert_three_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Function.Surjective (flatLinearProductMap lambda ell) := by
  have hKdim : Module.finrank ℝ
      (leftApolarKernel lambda 1 5) = 0 :=
    finrank_leftApolarKernel_one_of_hilbert_eq_three h1
  have hker : Module.finrank ℝ
      (LinearMap.ker (flatLinearProductMap lambda ell)) = 0 := by
    rw [ker_flatLinearProductMap, flatApolarColon12_eq_of_flat hflat,
      hKdim]
  have hrankNullity :=
    (flatLinearProductMap lambda ell).finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ
      (LinearMap.range (flatLinearProductMap lambda ell)) = 3 := by
    rw [hker, finrank_form_one] at hrankNullity
    omega
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  calc
    Module.finrank ℝ (LinearMap.range (flatLinearProductMap lambda ell)) =
        3 := hrange
    _ = Module.finrank ℝ (ApolarPieceTwo lambda) := by
      rw [finrank_apolarPieceTwo_eq_hilbert, h2]

/-- Every element of the essential flat `(3,3)` operator algebra has a
linear representative. -/
theorem flatRhoOne_surjective_of_hilbert_three_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Function.Surjective (flatRhoOne hflat) := by
  apply flatRhoOne_surjective_of_flatLinearProductMap_surjective hflat
  exact flatLinearProductMap_surjective_of_hilbert_three_three hflat h1 h2

/-- In the essential flat `(3,3)` branch the linear representative is
unique as well. -/
theorem flatRhoOne_injective_of_hilbert_three_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (_h2 : apolarHilbertValue lambda 2 4 = 3) :
    Function.Injective (flatRhoOne hflat) := by
  intro x y hxy
  have heval := congrArg (flatOperatorEvaluation hflat) hxy
  simp only [flatOperatorEvaluation_flatRhoOne] at heval
  have hdiff : x - y ∈
      LinearMap.ker (flatLinearProductMap lambda ell) := by
    rw [LinearMap.mem_ker, map_sub, heval, sub_self]
  have hdiffK : x - y ∈ leftApolarKernel lambda 1 5 := by
    rw [ker_flatLinearProductMap,
      flatApolarColon12_eq_of_flat hflat] at hdiff
    exact hdiff
  have hKbot : leftApolarKernel lambda 1 5 = ⊥ :=
    Submodule.finrank_eq_zero.mp
      (finrank_leftApolarKernel_one_of_hilbert_eq_three h1)
  rw [hKbot] at hdiffK
  exact sub_eq_zero.mp (by simpa using hdiffK)

/-- Linear forms are linearly equivalent to the essential flat `(3,3)`
operator algebra. -/
def flatRhoOneEquivOfHilbertThreeThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Form 1 ≃ₗ[ℝ] FlatOperatorAlgebra hflat :=
  LinearEquiv.ofBijective (flatRhoOne hflat)
    ⟨flatRhoOne_injective_of_hilbert_three_three hflat h1 h2,
      flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2⟩

/-- Thus the finite multiplier test in the essential `(3,3)` branch may be
chosen to consist of three honest linear-form classes. -/
theorem span_range_flatRhoOne_eq_top_of_hilbert_three_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Submodule.span ℝ (Set.range (flatRhoOne hflat)) = ⊤ := by
  apply top_unique
  intro r _hr
  obtain ⟨x, rfl⟩ :=
    flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2 r
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The images of the three standard projective linear coordinates form a
basis of the essential flat `(3,3)` operator algebra. -/
def essentialFlat33StandardLinearOperatorBasis
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.Basis (Fin 3) ℝ (FlatOperatorAlgebra hflat) :=
  taggedStandardLinearBasis.map
    (flatRhoOneEquivOfHilbertThreeThree hflat h1 h2)

@[simp] theorem essentialFlat33StandardLinearOperatorBasis_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (j : Fin 3) :
    essentialFlat33StandardLinearOperatorBasis hflat h1 h2 j =
      flatRhoOne hflat (taggedStandardLinearBasis j) := rfl

/-- In the essential `(3,3)` case, universal exactness can be checked using
only multiplication by the three standard linear-coordinate classes. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_standardLinear_mul_classes
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m c ≠ 0 ∧
          ∀ j : Fin 3,
            (fun i ↦
              flatRhoOne hflat (taggedStandardLinearBasis j) * c i) ∈
              flatCubicSyzygyClassSpace hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_local_span_mul_classes
    hu ell hflat
      (essentialFlat33StandardLinearOperatorBasis hflat h1 h2)
      (essentialFlat33StandardLinearOperatorBasis hflat h1 h2).span_eq
  intro m
  obtain ⟨c, hcne, hc⟩ := hlocal m
  refine ⟨c, hcne, ?_⟩
  intro j
  simpa using hc j

end TernarySextic
