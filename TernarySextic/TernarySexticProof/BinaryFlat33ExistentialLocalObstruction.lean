import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuarticDefectBound
import TernarySextic.TernarySexticProof.EssentialFlat33ExistentialLocalObstruction
import TernarySextic.TernarySexticProof.BinaryFlat33AdaptedPivotGlobalPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Existential binary local relations

The binary `(3,3)` argument is existential: at each maximal component one
may choose a cofactor relation after imposing the degree-six obstruction.
This file packages that exact finite-dimensional problem.  In particular it
does not select one cofactor relation in advance and does not assert ambient
pivot saturation.

The quartic defect estimate in `BinaryFlat33PivotQuarticDefectBound` is the
polynomial input for bounding the range of the obstruction map below. -/

/-- The two cofactor rows, with only their underlying real-linear structure
retained. -/
def binaryFlat33CofactorRelationMapReal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 2 → FlatOperatorAlgebra hflat) :=
  (flat33CofactorRelationMap a c).restrictScalars ℝ

/-- Algebra-valued cofactor vectors whose two row values vanish at a fixed
maximal residue. -/
def binaryFlat33LocalCofactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  (Submodule.pi Set.univ (fun _ : Fin 2 ↦
    maximalIdealRealSubmodule m)).comap
      (binaryFlat33CofactorRelationMapReal hflat a c)

theorem mem_binaryFlat33LocalCofactorRelationSpace_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 5 → FlatOperatorAlgebra hflat) :
    z ∈ binaryFlat33LocalCofactorRelationSpace hflat a c m ↔
      ∀ j : Fin 2, flat33CofactorRelationMap a c z j ∈ m.asIdeal := by
  rw [binaryFlat33LocalCofactorRelationSpace]
  constructor
  · intro hz j
    exact hz j (Set.mem_univ j)
  · intro hz j _hj
    exact hz j

/-- The invisible local relations, namely the vectors all of whose
coordinates vanish in the chosen residue field. -/
def binaryFlat33InvisibleLocalCofactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  binaryFlat33LocalCofactorRelationSpace hflat a c m ⊓
    Submodule.pi Set.univ
      (fun _ : Fin 5 ↦ maximalIdealRealSubmodule m)

theorem mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 5 → FlatOperatorAlgebra hflat) :
    z ∈ binaryFlat33InvisibleLocalCofactorRelationSpace hflat a c m ↔
      z ∈ binaryFlat33LocalCofactorRelationSpace hflat a c m ∧
        maximalResidueVector m z = 0 := by
  rw [binaryFlat33InvisibleLocalCofactorRelationSpace, Submodule.mem_inf]
  constructor
  · rintro ⟨hz, hinvis⟩
    refine ⟨hz, ?_⟩
    funext i
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr
    exact hinvis i (Set.mem_univ i)
  · rintro ⟨hz, hinvis⟩
    refine ⟨hz, ?_⟩
    intro i _hi
    have hi := congrFun hinvis i
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hi

/-- The invisible subspace regarded inside the local relation space. -/
def binaryFlat33InvisibleLocalRelationPart
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (binaryFlat33LocalCofactorRelationSpace hflat a c m) :=
  (binaryFlat33InvisibleLocalCofactorRelationSpace hflat a c m).comap
    (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype

/-- The three degree-six obstruction classes of a socle-localized binary
local cofactor relation. -/
def binaryFlat33SocleLocalObstructionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    binaryFlat33LocalCofactorRelationSpace hflat a c m →ₗ[ℝ]
      (Fin 3 → EssentialFlat33SelectedFactorKernelQuotient
        hu ell hflat) :=
  (essentialFlat33FinBasisFactorProductObstructionMap
      hu ell hflat h2).comp
    ((flatLeftMulVectorReal sigma).comp
      (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype)

/-- Local cofactor relations on which the full universal cubic obstruction
vanishes after multiplication by the chosen socle scalar. -/
def binaryFlat33GoodSocleLocalRelationSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    Submodule ℝ (binaryFlat33LocalCofactorRelationSpace hflat a c m) :=
  LinearMap.ker
    (binaryFlat33SocleLocalObstructionMap
      hu ell hflat h2 a c m sigma)

/-- Exact existential condition: the good kernel contains a relation visible
in the residue field. -/
def HasBinaryFlat33VisibleGoodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ¬ binaryFlat33GoodSocleLocalRelationSpace
          hu ell hflat h2 a c m sigma ≤
        binaryFlat33InvisibleLocalRelationPart hflat a c m

/-- The numerical form needed by the binary blueprint.  The local residue
kernel supplies at least three visible real directions, while the quartic
division is required to leave obstruction rank at most two. -/
theorem binaryFlat33_visibleGoodLocalRelation_of_range_le_two_of_codim_ge_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hrange : Module.finrank ℝ
        (LinearMap.range (binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma)) ≤ 2)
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
          (binaryFlat33InvisibleLocalRelationPart hflat a c m) + 3 ≤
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
      2 + Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) := by
    omega
  omega

/-- The exact local noncontainment criterion gives the adapted universal
class required by the global binary branch. -/
theorem binaryFlat33_socleAdaptedUniversalClass_of_visibleGoodLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hgood : HasBinaryFlat33VisibleGoodSocleLocalRelation
      hu ell hflat h2 a c) :
    HasBinaryFlat33SocleAdaptedUniversalClass hu ell hflat a c := by
  intro m sigma hsigma hsigmaSocle
  obtain ⟨z, hzGood, hzVisible⟩ :=
    SetLike.not_le_iff_exists.mp (hgood m sigma hsigma hsigmaSocle)
  refine ⟨z.1, ⟨?_, ?_⟩, ?_⟩
  · exact (mem_binaryFlat33LocalCofactorRelationSpace_iff
      hflat a c m z.1).mp z.2
  · intro hzero
    apply hzVisible
    exact (mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
      hflat a c m z.1).mpr ⟨z.2, hzero⟩
  · apply
      (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
        hu ell hflat h2 (leftMulVector sigma z.1)).mp
    apply LinearMap.mem_ker.mpr
    simpa [binaryFlat33GoodSocleLocalRelationSpace,
      binaryFlat33SocleLocalObstructionMap] using
      (LinearMap.mem_ker.mp hzGood)

/-- Rank-level form of the exact existential binary criterion. -/
def HasGcdFreeRankThreeBinaryVisibleGoodSocleLocalRelation : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33VisibleGoodSocleLocalRelation
        hu ell hflat h2 a c

theorem hasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence_of_visibleGood
    (hgood : HasGcdFreeRankThreeBinaryVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  exact binaryFlat33_socleAdaptedUniversalClass_of_visibleGoodLocalRelation
    hu ell hflat h2 a c
      (hgood B p u hu hfocp hli hgcdFree hrank h1
        ell hflat h2 h3 e g a c he hg hdecomp)

end TernarySextic
