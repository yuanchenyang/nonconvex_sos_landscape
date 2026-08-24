import TernarySextic.TernarySexticProof.BinaryFlat33LocalRelationCodimension

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The nonreal visible-good dimension endpoint

At a nonreal residue the local cofactor relation space has at least six
visible real directions.  Thus an obstruction of real rank at most four
cannot kill every visible direction. -/

theorem binaryFlat33_visibleGoodLocalRelation_of_range_le_four_of_codim_ge_six
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hrange : Module.finrank ℝ
        (LinearMap.range (binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma)) ≤ 4)
    (hmono : LinearMap.ker (binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma) ≤
        binaryFlat33InvisibleLocalRelationPart hflat a c m →
      Module.finrank ℝ
          (LinearMap.ker (binaryFlat33SocleLocalObstructionMap
            hu ell hflat h2 a c m sigma)) ≤
        Module.finrank ℝ
          (binaryFlat33InvisibleLocalRelationPart hflat a c m))
    (hnull : Module.finrank ℝ
          (LinearMap.range (binaryFlat33SocleLocalObstructionMap
            hu ell hflat h2 a c m sigma)) +
        Module.finrank ℝ
          (LinearMap.ker (binaryFlat33SocleLocalObstructionMap
            hu ell hflat h2 a c m sigma)) =
        Module.finrank ℝ
          (binaryFlat33LocalCofactorRelationSpace hflat a c m))
    (hcodim : Module.finrank ℝ
          (binaryFlat33InvisibleLocalRelationPart hflat a c m) + 6 ≤
        Module.finrank ℝ
          (binaryFlat33LocalCofactorRelationSpace hflat a c m)) :
    ¬ binaryFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a c m sigma ≤
      binaryFlat33InvisibleLocalRelationPart hflat a c m := by
  intro hle
  have hker : Module.finrank ℝ
      (LinearMap.ker (binaryFlat33SocleLocalObstructionMap
        hu ell hflat h2 a c m sigma)) ≤
      Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) :=
    hmono hle
  have htotal : Module.finrank ℝ
      (binaryFlat33LocalCofactorRelationSpace hflat a c m) ≤
      4 + Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) := by
    omega
  omega

end TernarySextic
