import TernarySextic.TernarySexticProof.FlatUniversalFiniteSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! # The blueprint-faithful one-local cubic lifting endpoint

Lemma 3.2 of the blueprint lifts a relation to cubic, not quadratic,
coefficient forms.  After passing to the flat coordinate algebra, the exact
amount used by the Hessian argument is one visible cubic-syzygy class on each
maximal component, together with stability under multiplication by the flat
algebra.  The latter is precisely membership in
`universalFlatCubicSyzygySubmodule`.

The predicate below retains an actual degree-three polynomial representative,
so the regularity obligation is visible rather than hidden in a residue-span
statement.  The two theorems show that it is exactly equivalent to the
existing faithful endpoint `HasNonzeroUniversalFlatCubicSyzygyResidues`. -/

/-- At each maximal component there is one exact cubic-coefficient factor
syzygy whose flat class is universal and remains nonzero in that residue. -/
def HasOneVisibleUniversalFlatCubicSyzygyLift
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ f : Fin 5 → Form 3,
      f ∈ LinearMap.ker
          (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
      flatRhoThreeVector hflat f ∈
        universalFlatCubicSyzygySubmodule hflat u hu ∧
      maximalResidueVector m (flatRhoThreeVector hflat f) ≠ 0

/-- Fixed-basis form of the regularity obligation in essential flat `(3,3)`.
At each maximal component one visible flat coefficient vector is chosen, and
only its three products by the canonical real basis of the length-three flat
algebra are required to have exact cubic-coefficient representatives. -/
def HasEssentialFlat33OneLocalCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      maximalResidueVector m c ≠ 0 ∧
      ∀ j : Fin 3,
        ∃ f : Fin 5 → Form 3,
          f ∈ LinearMap.ker
              (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
          flatRhoThreeVector hflat f = fun i ↦
            flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * c i

/-- The three explicit degree-three lifts are enough: the canonical flat
basis spans the algebra, so the chosen visible vector is universal. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hlift : HasEssentialFlat33OneLocalCubicFinBasisLifts
      hu ell hflat h2) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_finBasis_mul_classes
    hu ell hflat h2
  intro m
  obtain ⟨c, hcVisible, hcLift⟩ := hlift m
  refine ⟨c, hcVisible, ?_⟩
  intro j
  obtain ⟨f, hfKernel, hfRho⟩ := hcLift j
  exact ⟨f, hfKernel, hfRho⟩

/-- Nonzero universal residues also supply the three explicit fixed-basis
degree-three representatives. -/
theorem oneLocalCubicFinBasisLifts_of_hasNonzeroUniversalFlatCubicSyzygyResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  intro m
  obtain ⟨d, hdSpan, hdne⟩ := hnonzero m
  obtain ⟨c, hcUniversal, hcResidue⟩ :=
    exists_mem_submodule_same_residue_of_mem_residueSpan
      (universalFlatCubicSyzygySubmodule hflat u hu) m d hdSpan
  refine ⟨c, ?_, ?_⟩
  · rw [hcResidue]
    exact hdne
  · intro j
    obtain ⟨f, hfKernel, hfRho⟩ :=
      hcUniversal (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
    exact ⟨f, hfKernel, hfRho⟩

/-- Hence the fixed-basis one-local cubic lifting statement is an exact,
nonredundant interface for the faithful universal-residue endpoint. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 ↔
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  constructor
  · exact
      hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
        hu ell hflat h2
  · exact
      oneLocalCubicFinBasisLifts_of_hasNonzeroUniversalFlatCubicSyzygyResidues
        hu ell hflat h2

/-- One visible universal cubic lift gives a nonzero generator of the honest
universal residue span at every maximal component. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneVisibleCubicLift
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hlift : HasOneVisibleUniversalFlatCubicSyzygyLift hu ell hflat) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨f, _hfker, hfUniversal, hfVisible⟩ := hlift m
  refine ⟨maximalResidueVector m (flatRhoThreeVector hflat f), ?_, hfVisible⟩
  apply Submodule.subset_span
  exact ⟨⟨flatRhoThreeVector hflat f, hfUniversal⟩, rfl⟩

/-- Conversely, a nonzero vector in the universal residue span can be lifted
to one global universal coefficient vector and then represented by an exact
degree-three polynomial syzygy. -/
theorem oneVisibleCubicLift_of_hasNonzeroUniversalFlatCubicSyzygyResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat) :
    HasOneVisibleUniversalFlatCubicSyzygyLift hu ell hflat := by
  intro m
  obtain ⟨d, hdSpan, hdne⟩ := hnonzero m
  obtain ⟨c, hcUniversal, hcResidue⟩ :=
    exists_mem_submodule_same_residue_of_mem_residueSpan
      (universalFlatCubicSyzygySubmodule hflat u hu) m d hdSpan
  have hcClass : c ∈ flatCubicSyzygyClassSpace hflat u hu := by
    simpa only [one_mul] using hcUniversal (1 : FlatOperatorAlgebra hflat)
  obtain ⟨f, hfKernel, hfRho⟩ := hcClass
  refine ⟨f, hfKernel, ?_, ?_⟩
  · rw [hfRho]
    exact hcUniversal
  · rw [hfRho, hcResidue]
    exact hdne

/-- The one-local degree-three lifting statement is exactly the faithful
nonzero universal-residue endpoint. -/
theorem oneVisibleUniversalFlatCubicSyzygyLift_iff_nonzeroResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasOneVisibleUniversalFlatCubicSyzygyLift hu ell hflat ↔
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  constructor
  · exact hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneVisibleCubicLift
      hu ell hflat
  · exact oneVisibleCubicLift_of_hasNonzeroUniversalFlatCubicSyzygyResidues
      hu ell hflat

end TernarySextic
