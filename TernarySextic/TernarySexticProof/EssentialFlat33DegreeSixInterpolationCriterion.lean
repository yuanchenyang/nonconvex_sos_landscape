import TernarySextic.TernarySexticProof.EssentialFlat33GlobalSelectedRegularity
import TernarySextic.TernarySexticProof.FlatCubicSyzygyGlobalLifting
import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # A fixed-degree interpolation criterion for the missing global step

The geometric proof of blueprint Lemma 3.2 uses Castelnuovo--Mumford
regularity to show that global sections of the degree-six syzygy sheaf
surject onto its restriction to the length-three apolar scheme.  The
projective regularity infrastructure needed to formalize that argument is
not presently available in mathlib.

This file records the exact finite-dimensional endpoint of that argument.
Its source is the space of *honest cubic-coefficient syzygies*, not the
selected target space itself.  The blueprint does not ask this map to hit
all `5 * 3 = 15` coefficient classes: it asks it to hit the augmented
relation space.  We prove below that the selected socle target lies in that
relation space, so the already defined degree-six relation-correction
criterion implies the desired selected inclusion.
-/

/-- Restrict an honest cubic-coefficient syzygy to the flat length-three
algebra, coordinate by coordinate.  The kernel in the domain imposes the
degree-six equation `sum u_i v_i = 0`. -/
def flatExactCubicSyzygyRestrictionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    LinearMap.ker
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) →ₗ[ℝ]
      (Fin 5 → FlatOperatorAlgebra hflat) :=
  (flatRhoThreeVector hflat).domRestrict
    (LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)))

@[simp] theorem flatExactCubicSyzygyRestrictionMap_apply
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (v : LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))) :
    flatExactCubicSyzygyRestrictionMap hu ell hflat v =
      flatRhoThreeVector hflat v := rfl

/-- The range of the concrete restriction map is definitionally the honest
flat cubic-syzygy class space used by the analytic argument. -/
theorem range_flatExactCubicSyzygyRestrictionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    LinearMap.range (flatExactCubicSyzygyRestrictionMap hu ell hflat) =
      flatCubicSyzygyClassSpace hflat u hu := by
  ext d
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

/-! ## The actual augmented-relation target -/

/-- Every selected socle target is an augmented flat relation.  This is the
formal local-algebra part of the global regularity route: the chosen local
relation has row values in `m`, multiplication by `sigma` kills those row
values, and multiplication by any flat basis vector preserves the kernel. -/
theorem essentialFlat33SelectedFlatTargetSpace_le_augmentedFactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
      essentialFlat33AugmentedFactorRelationSpace hflat a s := by
  let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
  have hzLocal : IsEssentialFlat33VisibleLocalAugmentedRelation
      hflat a s m z :=
    essentialFlat33SelectedLocalAugmentedRelation_visible hflat a s m
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzLocal.1
  unfold essentialFlat33SelectedFlatTargetSpace
  dsimp only
  rw [Submodule.span_le]
  intro d hd
  obtain ⟨j, rfl⟩ := hd
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrSigmaZ : r • (sigma • z) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
        r hsigmaZ
  unfold essentialFlat33AugmentedFactorRelationSpace
  refine ⟨r • (sigma • z), hrSigmaZ, ?_⟩
  funext i
  rfl

/-- The exact degree-six correction statement on the augmented relation
space implies the selected global regularity inclusion.  Unlike full
surjectivity onto all fifteen coefficient classes, this is precisely the
bounded finite-dimensional shadow of blueprint Lemma 3.2. -/
theorem essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_relationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hcorrect : HasEssentialFlat33CubicDegreeSixRelationCorrection
      hu ell hflat a s) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
      flatCubicSyzygyClassSpace hflat u hu := by
  have hsurj : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s :=
    (essentialFlat33_cubicRestrictionSurjectivity_iff_degreeSixRelationCorrection
      hu ell hflat a s).mpr hcorrect
  refine (essentialFlat33SelectedFlatTargetSpace_le_augmentedFactorRelationSpace
    hflat h2 a s m sigma hsigmaSocle).trans ?_
  rintro d ⟨k, hk, rfl⟩
  exact hsurj k hk

/-- A single equality of concrete degree-six image dimensions suffices for
the selected inclusion.  This is the shortest currently formalized bridge
from a degree-bounded interpolation calculation to the desired target. -/
theorem essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_relationImageFinrankEq
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hrank : Module.finrank ℝ
        ((LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))) =
      Module.finrank ℝ
        (((essentialFlat33AugmentedFactorRelationSpace hflat a s).comap
          (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu)))) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
      flatCubicSyzygyClassSpace hflat u hu := by
  apply essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_relationCorrection
    hu h2 ell hflat a s m sigma hsigmaSocle
  exact
    (essentialFlat33_cubicDegreeSixRelationCorrection_iff_finrank_eq
      hu ell hflat a s).mpr hrank

/-- Full degree-six interpolation is exactly surjectivity of the honest
syzygy restriction map. -/
theorem flatExactCubicSyzygyRestrictionMap_surjective_iff_classSpace_eq_top
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    Function.Surjective (flatExactCubicSyzygyRestrictionMap hu ell hflat) ↔
      flatCubicSyzygyClassSpace hflat u hu = ⊤ := by
  rw [← LinearMap.range_eq_top]
  rw [range_flatExactCubicSyzygyRestrictionMap]

/-- Equivalent correction formulation: every degree-six factor product can
be cancelled by cubic coefficients vanishing on the flat scheme.  This is
the finite-dimensional shadow of the sheaf-cohomology vanishing in the
blueprint. -/
theorem flatExactCubicSyzygyRestrictionMap_surjective_iff_degreeSixCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    Function.Surjective (flatExactCubicSyzygyRestrictionMap hu ell hflat) ↔
      HasFlatCubicDegreeSixCorrection hflat u hu := by
  rw [flatExactCubicSyzygyRestrictionMap_surjective_iff_classSpace_eq_top,
    flatCubicSyzygyClassSpace_eq_top_iff_degreeSixCorrection]

/-- The concrete degree-six interpolation statement implies all three
socle-selected restrictions required in the essential `(3,3)` branch. -/
theorem essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_degreeSixInterpolation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hinterp : Function.Surjective
      (flatExactCubicSyzygyRestrictionMap hu ell hflat)) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
      flatCubicSyzygyClassSpace hflat u hu := by
  have htop : flatCubicSyzygyClassSpace hflat u hu = ⊤ :=
    (flatExactCubicSyzygyRestrictionMap_surjective_iff_classSpace_eq_top
      hu ell hflat).mp hinterp
  rw [htop]
  exact le_top

/-- In the essential `(3,3)` case the bounded interpolation target has
dimension exactly fifteen.  Hence the global sheaf argument can be replaced
by the single concrete rank computation below. -/
theorem finrank_flatExactCubicSyzygyRestrictionMap_range_eq_fifteen_iff_surjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    Module.finrank ℝ
        (LinearMap.range
          (flatExactCubicSyzygyRestrictionMap hu ell hflat)) = 15 ↔
      Function.Surjective
        (flatExactCubicSyzygyRestrictionMap hu ell hflat) := by
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : FiniteDimensional ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Finite.pi
      (h := fun _i ↦ instModuleFiniteFlatOperatorAlgebra hflat)
  have hcodim : Module.finrank ℝ
      (Fin 5 → FlatOperatorAlgebra hflat) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_flatOperatorAlgebra hflat, h2]
    norm_num
  constructor
  · intro hrank
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq
      (K := ℝ) (V := Fin 5 → FlatOperatorAlgebra hflat)
      (hrank.trans hcodim.symm)
  · intro hsurj
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hcodim]

/-- Consequently, a rank-fifteen certificate for the concrete bounded
restriction map proves the selected global regularity inclusion. -/
theorem essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_finrank_fifteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hrank : Module.finrank ℝ
      (LinearMap.range
        (flatExactCubicSyzygyRestrictionMap hu ell hflat)) = 15) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
      flatCubicSyzygyClassSpace hflat u hu := by
  apply essentialFlat33SelectedFlatTargetSpace_le_classSpace_of_degreeSixInterpolation
    hu h2 ell hflat a s m sigma
  exact
    (finrank_flatExactCubicSyzygyRestrictionMap_range_eq_fifteen_iff_surjective
      hu h2 ell hflat).mp hrank

end TernarySextic
