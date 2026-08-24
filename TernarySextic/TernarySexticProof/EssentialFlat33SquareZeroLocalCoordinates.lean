import TernarySextic.TernarySexticProof.EssentialFlat33ResidueRankOneCoordinates
import TernarySextic.TernarySexticProof.BinaryFlatFiniteIdealDimensions
import TernarySextic.TernarySexticProof.BinaryProductDimensions

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Linear coordinates at a real square-zero length-three component -/

/-- If a finite real algebra has dimension three and a quotient has
dimension one, the underlying real subspace of the quotient ideal has
dimension two.  This is the complementary dimension calculation to
`finrank_restrictScalars_ideal_eq_one_of_three_two`. -/
theorem finrank_restrictScalars_ideal_eq_two_of_three_one
    {A : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A]
    (I : Ideal A)
    (hA : Module.finrank ℝ A = 3)
    (hK : Module.finrank ℝ (A ⧸ I) = 1) :
    Module.finrank ℝ (I.restrictScalars ℝ) = 2 := by
  let q := (Ideal.Quotient.mkₐ ℝ I).toLinearMap
  have hsurjective : Function.Surjective q :=
    Ideal.Quotient.mkₐ_surjective ℝ I
  have hrange : LinearMap.range q = ⊤ :=
    LinearMap.range_eq_top.mpr hsurjective
  have hrank := q.finrank_range_add_finrank_ker
  rw [hrange, finrank_top,
    ker_idealQuotientMk_toLinearMap_eq_restrictScalars,
    hK, hA] at hrank
  omega

/-- Linear forms whose flat classes lie in a chosen maximal ideal. -/
def essentialFlat33MaximalLinearSubspace
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Form 1) :=
  (maximalIdealRealSubmodule m).comap (flatRhoOne hflat)

/-- In a three-dimensional flat algebra with real residue, the maximal ideal
has real dimension two. -/
theorem finrank_maximalIdealRealSubmodule_eq_two_of_flat33_real
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ (maximalIdealRealSubmodule m) = 2 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hrealDim : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  let algR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  let modR : Module ℝ (FlatOperatorAlgebra hflat) := algR.toModule
  have hmod : modR = instModuleFlatOperatorAlgebra hflat := rfl
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) := algR
  letI : Module ℝ (FlatOperatorAlgebra hflat) := modR
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) := by
    simpa only [hmod] using instModuleFiniteFlatOperatorAlgebra hflat
  let finiteAlg : @Module.Finite ℝ (FlatOperatorAlgebra hflat)
      _ _ algR.toModule := instModuleFiniteFlatOperatorAlgebra hflat
  have htotal' : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    simpa only [hmod] using htotal
  have hdim := @finrank_restrictScalars_ideal_eq_two_of_three_one
    (FlatOperatorAlgebra hflat)
    (instCommRingFlatOperatorAlgebra hflat) algR finiteAlg
    m.asIdeal htotal' hrealDim
  simpa only [hmod, maximalIdealRealSubmodule] using hdim

/-- Pulling the maximal ideal back through the essential `rho₁` equivalence
gives a two-dimensional plane of linear forms. -/
theorem finrank_essentialFlat33MaximalLinearSubspace_eq_two
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
      (essentialFlat33MaximalLinearSubspace hflat m) = 2 := by
  let E := flatRhoOneEquivOfHilbertThreeThree hflat h1 h2
  let W := essentialFlat33MaximalLinearSubspace hflat m
  let EW : W ≃ₗ[ℝ] maximalIdealRealSubmodule m := {
    toFun x := ⟨E x.1, x.2⟩
    invFun y := ⟨E.symm y.1, by
      change E (E.symm y.1) ∈ maximalIdealRealSubmodule m
      simpa only [E.apply_symm_apply] using y.2⟩
    left_inv x := by
      apply Subtype.ext
      exact E.symm_apply_apply x.1
    right_inv y := by
      apply Subtype.ext
      exact E.apply_symm_apply y.1
    map_add' x y := by
      apply Subtype.ext
      exact E.map_add x.1 y.1
    map_smul' r x := by
      apply Subtype.ext
      exact E.map_smul r x.1
  }
  exact (LinearEquiv.finrank_eq EW).trans
    (finrank_maximalIdealRealSubmodule_eq_two_of_flat33_real
      hflat h2 m hreal)

/-- If the whole maximal ideal is square-zero, every product of two maximal
linear coordinates belongs to the quadratic apolar kernel. -/
theorem binaryQuadrics_essentialFlat33MaximalLinearSubspace_le_ker
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hsquare : ∀ r ∈ m.asIdeal, ∀ t ∈ m.asIdeal, r * t = 0) :
    binaryQuadrics (essentialFlat33MaximalLinearSubspace hflat m) ≤
      LinearMap.ker (flatRhoTwo hflat) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨wt, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [flatRhoTwo_formMul]
  exact hsquare _ wt.1.2 _ wt.2.2

/-- In the real square-zero length-three case, the three quadratic apolar
generators are exactly the binary quadrics on the maximal linear plane. -/
theorem binaryQuadrics_essentialFlat33MaximalLinearSubspace_eq_ker
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hsquare : ∀ r ∈ m.asIdeal, ∀ t ∈ m.asIdeal, r * t = 0) :
    binaryQuadrics (essentialFlat33MaximalLinearSubspace hflat m) =
      LinearMap.ker (flatRhoTwo hflat) := by
  let W := essentialFlat33MaximalLinearSubspace hflat m
  have hW : Module.finrank ℝ W = 2 :=
    finrank_essentialFlat33MaximalLinearSubspace_eq_two
      hflat h1 h2 m hreal
  have hle : binaryQuadrics W ≤ LinearMap.ker (flatRhoTwo hflat) :=
    binaryQuadrics_essentialFlat33MaximalLinearSubspace_le_ker
      hflat m hsquare
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hker : LinearMap.ker (flatRhoTwo hflat) =
      leftApolarKernel lambda 2 4 := by
    ext q
    exact flatRhoTwo_eq_zero_iff hflat q
  rw [finrank_binaryQuadrics_eq_three_of_finrank_eq_two W hW,
    hker, finrank_leftApolarKernel_two_of_hilbert_eq_three h2]

end TernarySextic
