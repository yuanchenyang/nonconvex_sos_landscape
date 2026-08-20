import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationCoprimeKernel
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationResidueGenerators
import TernarySextic.TernarySexticProof.RealResidue

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Honest residue spaces in the coprime flat `(4,4)` branch.

The global linear-syzygy kernel has already been identified with the
preimage of the scalar quadratic Koszul line.  Here that identity is
transported all the way to the actual residue module used by interpolation.
The sharp real/nonreal criterion then turns the two genuine remaining
fiber bounds—nonzero at real residues and dimension at least three at
nonreal residues—into the full interpolation package. -/

/-- Residue span obtained by evaluating the row--Koszul description of the
global linear-syzygy kernel. -/
def coprime44RowSyzygyResidueSpan
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (q : Fin 2 → Form 2)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
  residueSpanOfGenerators
    (fun s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
        (quadraticCofactorRowMap
          (quadraticPairCofactors q (admissiblePointCubics u hu) hqRange)) ↦
      flatRhoOneVector hflat (s : Fin 5 → Form 1)) m

/-- In the coprime branch the residue span of honest global linear
syzygies is definitionally the span obtained from the row--Koszul kernel;
no pointwise cofactor relation has been added. -/
theorem flatLinearSyzygyGeneratorResidueSpan_eq_coprime44Row
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (q : Fin 2 → Form 2)
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    flatLinearSyzygyGeneratorResidueSpan hflat u hu m =
      coprime44RowSyzygyResidueSpan hflat u hu q hqRange m := by
  unfold flatLinearSyzygyGeneratorResidueSpan
  unfold coprime44RowSyzygyResidueSpan
  have hker : LinearMap.ker (factorLinearSyzygyMap u hu) =
      (ℝ ∙ quadraticPairQuadraticKoszul q).comap
        (quadraticCofactorRowMap
          (quadraticPairCofactors q
            (admissiblePointCubics u hu) hqRange)) := by
    change LinearMap.ker
        (indexedFormMulMap (admissiblePointCubics u hu)) = _
    exact ker_indexedFormMulMap_quadraticPairCofactors
      hqLI hnoCommon hqRange
  rw [hker]

/-! The sharp residue criterion, abstracted from the flat algebra so its
quotient instances follow a single commutative-ring path. -/

/-- Exact bounds needed for nonisotropy of a family of residue subspaces:
the fiber is nonzero everywhere, and has dimension at least three whenever
the residue field is not one-dimensional over `ℝ`. -/
def HasSharpNonisotropicResidueBounds
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : ∀ m : MaximalSpectrum R,
      Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal)) : Prop :=
  ∀ m : MaximalSpectrum R, by
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact W m ≠ ⊥ ∧
      (Module.finrank ℝ (R ⧸ m.asIdeal) ≠ 1 →
        3 ≤ Module.finrank (R ⧸ m.asIdeal) (W m))

/-- The sharp bounds produce a nonisotropic vector in every residue
subspace. -/
theorem exists_nonisotropic_of_sharpResidueBounds
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (W : ∀ m : MaximalSpectrum R,
      Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal))
    (hW : HasSharpNonisotropicResidueBounds W) :
    ∀ m : MaximalSpectrum R,
      ∃ d : Fin 5 → R ⧸ m.asIdeal,
        d ∈ W m ∧ coefficientSumSq d ≠ 0 := by
  intro m
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  exact exists_mem_sum_sq_ne_zero_of_sharp_residue_bounds
    (W m) (hW m).1 (hW m).2

/-- The sharp residue bounds specialized to the explicit instance stack of
the flat operator algebra. -/
def HasSharpCoprime44RowSyzygyResidueBounds
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (q : Fin 2 → Form 2)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q)) : Prop := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  exact @HasSharpNonisotropicResidueBounds
    (FlatOperatorAlgebra hflat) commRingR algebraR
    (coprime44RowSyzygyResidueSpan hflat u hu q hqRange)

/-- Sharp bounds on the honest row--Koszul residue spaces imply local
nonisotropy of the stable global linear-syzygy module. -/
theorem hasNonisotropicFlatLinearSyzygyResidues_of_coprime44RowBounds
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 2 → Form 2)
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q))
    (hbounds : HasSharpCoprime44RowSyzygyResidueBounds
      hflat u hu q hqRange) :
    HasNonisotropicFlatLinearSyzygyResidues hu ell hflat := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  change @HasSharpNonisotropicResidueBounds
    (FlatOperatorAlgebra hflat) commRingR algebraR
    (coprime44RowSyzygyResidueSpan hflat u hu q hqRange) at hbounds
  apply hasNonisotropicFlatLinearSyzygyResidues_of_generators
  intro m
  obtain ⟨d, hd, hdSq⟩ :=
    @exists_nonisotropic_of_sharpResidueBounds
      (FlatOperatorAlgebra hflat) commRingR algebraR finiteR
      (coprime44RowSyzygyResidueSpan hflat u hu q hqRange)
      hbounds m
  refine ⟨d, ?_, hdSq⟩
  rw [flatLinearSyzygyGeneratorResidueSpan_eq_coprime44Row
    hflat u hu q hqLI hnoCommon hqRange m]
  exact hd

/-- The coprime row--Koszul fiber bounds construct the full exact flat
syzygy interpolation data. -/
def flatSyzygyInterpolationData_of_coprime44RowBounds
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 2 → Form 2)
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q))
    (hbounds : HasSharpCoprime44RowSyzygyResidueBounds
      hflat u hu q hqRange) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_linearSyzygyResidues hu ell hflat
    (hasNonisotropicFlatLinearSyzygyResidues_of_coprime44RowBounds
      hu ell hflat q hqLI hnoCommon hqRange hbounds)

end TernarySextic
