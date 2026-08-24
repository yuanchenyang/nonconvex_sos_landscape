import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalSocleCoordinateCollapse
import TernarySextic.TernarySexticProof.BinaryFlat33VisibleGoodDimension
import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Unconditional canonical binary `(3,3)` persistence

The canonical complete-intersection witnesses give a nonzero scalar pivot.
At each maximal component, the scalar quartic defect has rank at most two;
socle residue coordinates turn this into rank at most two in the real case
and four in the nonreal case.  The visible local relation space has the
matching gaps three and six, so a visible good relation exists.
-/

/-- The canonical binary rank-three witnesses always admit a visible good
socle-local relation. -/
theorem gcdFreeRankThreeBinaryCanonicalVisibleGoodSocleLocalRelation :
    HasGcdFreeRankThreeBinaryCanonicalVisibleGoodSocleLocalRelation := by
  intro B p u hu _hfocp hli hgcdFree _hrank _h1 ell hflat h2 _h3
    e g a c he hg hK1ap hK3 hdecomp
  have hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e :=
    ker_flatRhoOne_eq_span_of_binaryFlat33CanonicalGenerator
      hflat e hK1ap
  have hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g :=
    ker_flatRhoThree_eq_binaryFlat33CompleteIntersectionCubicSpace
      hflat e g hK1ap hK3
  have heVal : e.1 ≠ 0 := by
    intro hz
    apply he
    exact Subtype.ext hz
  obtain ⟨k, hk⟩ := exists_scalarCofactor_ne_zero_of_gcdFree
    hu e g a c heVal hdecomp hgcdFree
  let pivot : Equiv.Perm (Fin 5) := Equiv.swap 4 k
  have hpivot : pivot 4 = k := by simp [pivot]
  have hc : c (pivot 4) ≠ 0 := by rwa [hpivot]
  intro m sigma _hsigma hsigmaSocle
  letI finiteFlat : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI finitePiFlat : FiniteDimensional ℝ
      (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Finite.pi
      (h := fun _i ↦ instModuleFiniteFlatOperatorAlgebra hflat)
  let Local := binaryFlat33LocalCofactorRelationSpace hflat a c m
  let Invisible := binaryFlat33InvisibleLocalRelationPart hflat a c m
  letI moduleLocal : Module ℝ Local := by
    infer_instance
  letI finiteLocal : Module.Finite ℝ Local :=
    @FiniteDimensional.finiteDimensional_submodule
      ℝ (Fin 5 → FlatOperatorAlgebra hflat)
      inferInstance inferInstance inferInstance finitePiFlat
      Local
  letI moduleInvisible : Module ℝ Invisible := by
    infer_instance
  letI finiteInvisible : Module.Finite ℝ Invisible :=
    @FiniteDimensional.finiteDimensional_submodule
      ℝ Local inferInstance inferInstance moduleLocal finiteLocal Invisible
  let O := binaryFlat33SocleLocalObstructionMap
    hu ell hflat h2 a c m sigma
  have hmono : LinearMap.ker O ≤ Invisible →
      Module.finrank ℝ (LinearMap.ker O) ≤ Module.finrank ℝ Invisible := by
    intro hle
    exact Submodule.finrank_mono hle
  have hnull : Module.finrank ℝ (LinearMap.range O) +
      Module.finrank ℝ (LinearMap.ker O) = Module.finrank ℝ Local :=
    @LinearMap.finrank_range_add_finrank_ker
      ℝ Local inferInstance inferInstance moduleLocal
      (Fin 3 → EssentialFlat33SelectedFactorKernelQuotient hu ell hflat)
      inferInstance inferInstance finiteLocal O
  by_cases hnonreal : IsNonrealFlatOperatorMaximalResidue m
  · have hrange :=
      finrank_range_binaryFlat33SocleLocalObstructionMap_le_four_of_nonreal
        hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m sigma
          hsigmaSocle hnonreal pivot hc
    have hcodim :=
      binaryFlat33_six_le_visibleLocalRelationCodimension_of_nonreal
        hflat a c m hnonreal
    exact
      binaryFlat33_visibleGoodLocalRelation_of_range_le_four_of_codim_ge_six
        hu ell hflat h2 a c m sigma hrange
          hmono hnull
          hcodim
  · have hrange :=
      finrank_range_binaryFlat33SocleLocalObstructionMap_le_two_of_real
        hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m sigma
          hsigmaSocle hnonreal pivot hc
    have hcodim := binaryFlat33_three_le_visibleLocalRelationCodimension
      hflat a c m
    exact
      binaryFlat33_visibleGoodLocalRelation_of_range_le_two_of_codim_ge_three
        hu ell hflat h2 a c m sigma hrange
          hmono hnull
          hcodim

/-- The unconditional canonical visible-good theorem supplies the exact
adapted universal class used by the binary rank-three interpolation branch. -/
theorem gcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence :
    HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence :=
  canonicalUniversalPersistence_of_canonicalVisibleGood
    gcdFreeRankThreeBinaryCanonicalVisibleGoodSocleLocalRelation

end TernarySextic
