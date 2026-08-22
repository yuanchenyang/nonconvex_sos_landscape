import TernarySextic.TernarySexticProof.BinaryFlatRangeFiberKernel
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedResidueEndpoints

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # From an honest range fiber to universal cubic syzygies

The pointwise kernel of a matrix over a maximal residue field can be larger
than the reductions of its global kernel.  `BinaryFlatRangeFiberKernel`
records the precise correction: a residue relation is honest exactly when a
lift has image in the maximal-ideal multiple of the global range.

This file connects that correction to the universal cubic-syzygy module.
It deliberately assumes an inclusion of the exact global kernel in the
universal module and a range-fiber lifting statement.  Thus it does not use
the false assertion that kernels commute with residue-field base change. -/

/-- A module over the flat operator algebra, re-expressed with the semiring
structure coming from the commutative-ring instance (the one used by
`MaximalSpectrum` and by the generic lemmas of this file). -/
abbrev moduleFlatOperatorAlgebraCommRingPath
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    {M : Type*} [AddCommMonoid M] [inst : Module (FlatOperatorAlgebra hflat) M] :
    @Module (FlatOperatorAlgebra hflat) M
      (instCommRingFlatOperatorAlgebra hflat).toCommSemiring.toSemiring _ :=
  inst

/-- Ideal multiplication on submodules over the flat operator algebra.
The ideal `m.asIdeal` of a maximal spectrum point is formed with the semiring
structure coming from the commutative-ring instance, while submodules are
formed with `Subalgebra.toSemiring`; instance search cannot identify the two
at reducible transparency, so the identification is performed here once. -/
instance (priority := 1100) instSMulIdealSubmoduleFlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    {M : Type*} [AddCommMonoid M] [inst : Module (FlatOperatorAlgebra hflat) M] :
    SMul (@Ideal (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat).toCommSemiring.toSemiring)
      (Submodule (FlatOperatorAlgebra hflat) M) :=
  let CR : Semiring (FlatOperatorAlgebra hflat) :=
    (instCommRingFlatOperatorAlgebra hflat).toCommSemiring.toSemiring
  let SA : Semiring (FlatOperatorAlgebra hflat) := inferInstance
  letI i1 : @Module (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat) CR
      (@NonUnitalNonAssocSemiring.toAddCommMonoid _
        (@NonAssocSemiring.toNonUnitalNonAssocSemiring _
          (@Semiring.toNonAssocSemiring _ SA))) :=
    Semiring.toModule
  letI i2 : @Module (FlatOperatorAlgebra hflat) M CR _ := inst
  letI i3 : @IsScalarTower (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat) M
      i1.toSMul inst.toSMul i2.toSMul :=
    ⟨fun x y z ↦ @mul_smul _ _ _ inst.toSemigroupAction x y z⟩
  @Submodule.instSMul (FlatOperatorAlgebra hflat) CR (FlatOperatorAlgebra hflat) SA i1
    M _ i2 inst i3

/-- Reduction modulo a maximal ideal preserves inclusions of exact global
submodules after taking the residue span. -/
theorem residueSpanOfSubmodule_mono_of_le
    {R : Type*} [CommRing R]
    {S U : Submodule R (Fin 5 → R)}
    (hSU : S ≤ U) (m : MaximalSpectrum R) :
    residueSpanOfSubmodule S m ≤ residueSpanOfSubmodule U m := by
  apply Submodule.span_mono
  rintro d ⟨c, rfl⟩
  exact ⟨⟨c, hSU c.2⟩, rfl⟩

/-- For the canonical quotient by a submodule, the range-fiber obstruction
is exactly membership in that submodule's honest residue span. -/
theorem mem_residueSpan_iff_exists_mkQ_rangeFiberLift
    {R : Type*} [CommRing R]
    (S : Submodule R (Fin 5 → R))
    (m : MaximalSpectrum R)
    (d : Fin 5 → R ⧸ m.asIdeal) :
    d ∈ residueSpanOfSubmodule S m ↔
      ∃ e : Fin 5 → R,
        maximalResidueVector m e = d ∧
          (⟨S.mkQ e, ⟨e, rfl⟩⟩ : LinearMap.range S.mkQ) ∈
            m.asIdeal •
              (⊤ : Submodule R (LinearMap.range S.mkQ)) := by
  simpa only [Submodule.ker_mkQ] using
    (mem_residueSpan_ker_iff_exists_rangeFiberLift S.mkQ m d)

/-- Subspace form of the canonical obstruction equivalence. -/
theorem candidate_le_residueSpan_iff_mkQ_rangeFiberLifts
    {R : Type*} [CommRing R]
    (S : Submodule R (Fin 5 → R))
    (m : MaximalSpectrum R)
    (D : Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal)) :
    D ≤ residueSpanOfSubmodule S m ↔
      ∀ d : D,
        ∃ e : Fin 5 → R,
          maximalResidueVector m e =
              (d : Fin 5 → R ⧸ m.asIdeal) ∧
            (⟨S.mkQ e, ⟨e, rfl⟩⟩ : LinearMap.range S.mkQ) ∈
              m.asIdeal •
                (⊤ : Submodule R (LinearMap.range S.mkQ)) := by
  constructor
  · intro hD d
    exact (mem_residueSpan_iff_exists_mkQ_rangeFiberLift S m d).1
      (hD d.2)
  · intro hD d hd
    exact (mem_residueSpan_iff_exists_mkQ_rangeFiberLift S m d).2
      (hD ⟨d, hd⟩)

/-- If the exact kernel of a global relation map lies in a larger module,
then any two-row range-fiber lifting theorem gives a three-dimensional honest
residue span in that larger module. -/
theorem three_le_finrank_residueSpan_of_kernel_le_of_twoRow_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (S : Submodule R (Fin 5 → R))
    (hker : LinearMap.ker T ≤ S)
    (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    ∀ (A : Fin 5 → Fin 2 → R ⧸ m.asIdeal),
      (∀ d : LinearMap.ker (twoRowRelationMap A),
        ∃ e : Fin 5 → R,
          maximalResidueVector m e =
              (d : Fin 5 → R ⧸ m.asIdeal) ∧
            (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
              m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) →
        3 ≤ Module.finrank (R ⧸ m.asIdeal)
          (residueSpanOfSubmodule S m) := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro A hA
  have hkerDim :
      3 ≤ Module.finrank (R ⧸ m.asIdeal)
        (residueSpanOfSubmodule (LinearMap.ker T) m) :=
    three_le_finrank_residueSpan_ker_of_twoRow_rangeFiberLifts T m A hA
  have hspan : residueSpanOfSubmodule (LinearMap.ker T) m ≤
      residueSpanOfSubmodule S m :=
    residueSpanOfSubmodule_mono_of_le hker m
  exact hkerDim.trans (Submodule.finrank_mono hspan)

/-- The corresponding nonisotropy endpoint.  Dimension at least three is
enough because the coordinate dot form on five variables has Witt index at
most two when two is nonzero. -/
theorem exists_nonisotropic_mem_residueSpan_of_kernel_le_of_twoRow_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (S : Submodule R (Fin 5 → R))
    (hker : LinearMap.ker T ≤ S)
    (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    (2 : R ⧸ m.asIdeal) ≠ 0 →
      ∀ (A : Fin 5 → Fin 2 → R ⧸ m.asIdeal),
        (∀ d : LinearMap.ker (twoRowRelationMap A),
          ∃ e : Fin 5 → R,
            maximalResidueVector m e =
                (d : Fin 5 → R ⧸ m.asIdeal) ∧
              (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
                m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) →
          ∃ d : Fin 5 → R ⧸ m.asIdeal,
            d ∈ residueSpanOfSubmodule S m ∧
              coefficientSumSq d ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro htwo A hA
  apply exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    htwo (residueSpanOfSubmodule S m)
  exact
    three_le_finrank_residueSpan_of_kernel_le_of_twoRow_rangeFiberLifts
      T S hker m A hA

/-- A weaker and often more useful form: it is enough to construct any
three-dimensional candidate residue subspace whose vectors have vanishing
range-fiber obstruction.  No assertion about the entire pointwise kernel is
needed. -/
theorem three_le_finrank_residueSpan_of_kernel_le_of_candidate_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (S : Submodule R (Fin 5 → R))
    (hker : LinearMap.ker T ≤ S)
    (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    ∀ (D : Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal)),
      3 ≤ Module.finrank (R ⧸ m.asIdeal) D →
        (∀ d : D,
          ∃ e : Fin 5 → R,
            maximalResidueVector m e =
                (d : Fin 5 → R ⧸ m.asIdeal) ∧
              (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
                m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) →
          3 ≤ Module.finrank (R ⧸ m.asIdeal)
            (residueSpanOfSubmodule S m) := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro D hDdim hD
  have hDker : D ≤ residueSpanOfSubmodule (LinearMap.ker T) m :=
    residueSubspace_le_residueSpan_ker_of_rangeFiberLifts T m D hD
  have hkerS : residueSpanOfSubmodule (LinearMap.ker T) m ≤
      residueSpanOfSubmodule S m :=
    residueSpanOfSubmodule_mono_of_le hker m
  exact hDdim.trans (Submodule.finrank_mono (hDker.trans hkerS))

/-- A three-dimensional range-fiber-honest candidate subspace contains an
honest nonisotropic universal residue vector whenever two is nonzero. -/
theorem exists_nonisotropic_mem_residueSpan_of_candidate_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (S : Submodule R (Fin 5 → R))
    (hker : LinearMap.ker T ≤ S)
    (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    (2 : R ⧸ m.asIdeal) ≠ 0 →
      ∀ (D : Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal)),
        3 ≤ Module.finrank (R ⧸ m.asIdeal) D →
          (∀ d : D,
            ∃ e : Fin 5 → R,
              maximalResidueVector m e =
                  (d : Fin 5 → R ⧸ m.asIdeal) ∧
                (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
                  m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) →
            ∃ d : Fin 5 → R ⧸ m.asIdeal,
              d ∈ residueSpanOfSubmodule S m ∧
                coefficientSumSq d ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro htwo D hDdim hD
  apply exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    htwo (residueSpanOfSubmodule S m)
  exact
    three_le_finrank_residueSpan_of_kernel_le_of_candidate_rangeFiberLifts
      T S hker m D hDdim hD

/-- A global relation presentation of the universal cubic-syzygy module is
range-fiber honest when its exact kernel is universal and, at every maximal
residue, a two-row candidate kernel has vanishing range-fiber obstruction.

This property is intentionally stronger than pointwise matrix rank.  The
second conjunct is the remaining local divisibility calculation in the
binary complete-intersection branches. -/
def HasUniversalFlatCubicTwoRowRangeFiberPresentation
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {M : Type*} [AddCommGroup M]
    [Module (FlatOperatorAlgebra hflat) M]
    (T : (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[
      FlatOperatorAlgebra hflat] M) : Prop :=
  LinearMap.ker T ≤ universalFlatCubicSyzygySubmodule hflat u hu ∧
    ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      ∃ A : Fin 5 → Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
        ∀ d : LinearMap.ker (twoRowRelationMap A),
          ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
            maximalResidueVector m e =
                (d : Fin 5 →
                  FlatOperatorAlgebra hflat ⧸ m.asIdeal) ∧
              (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
                m.asIdeal •
                  (⊤ : Submodule (FlatOperatorAlgebra hflat)
                    (LinearMap.range T))

/-- A range-fiber-honest two-row presentation supplies the actual universal
cubic-syzygy residue hypothesis required by flat interpolation. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_rangeFiberPresentation
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {M : Type*} [AddCommGroup M]
    [Module (FlatOperatorAlgebra hflat) M]
    (T : (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[
      FlatOperatorAlgebra hflat] M)
    (hpresentation : HasUniversalFlatCubicTwoRowRangeFiberPresentation
      hu hflat T) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat := by
  obtain ⟨hker, hfiber⟩ := hpresentation
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  obtain ⟨A, hA⟩ := hfiber m
  letI := moduleFlatOperatorAlgebraCommRingPath hflat (M := M)
  exact
    exists_nonisotropic_mem_residueSpan_of_kernel_le_of_twoRow_rangeFiberLifts
      T (universalFlatCubicSyzygySubmodule hflat u hu) hker m
        (two_ne_zero_flatOperatorMaximalResidue m) A hA

/-- The same honest range-fiber presentation directly constructs the flat
interpolation datum used by the landscape proof. -/
def flatSyzygyInterpolationData_of_rangeFiberPresentation
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {M : Type*} [AddCommGroup M]
    [Module (FlatOperatorAlgebra hflat) M]
    (T : (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[
      FlatOperatorAlgebra hflat] M)
    (hpresentation : HasUniversalFlatCubicTwoRowRangeFiberPresentation
      hu hflat T) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues hu ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_rangeFiberPresentation
      hu hflat T hpresentation)

/-! ## The canonical quotient obstruction

For the actual application no auxiliary global relation map has to be
guessed.  Quotient the coefficient module by the universal syzygy submodule
itself.  Its exact kernel is definitionally the desired module, and its
range-fiber obstruction says precisely that a pointwise residue relation can
be corrected to an honest universal relation. -/

/-- Every pointwise relation in a prescribed two-row residue matrix is
range-fiber liftable through the canonical quotient by the universal cubic
syzygy module.  This is the honest local divisibility statement left in the
binary branches. -/
def HasUniversalFlatCubicTwoRowRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (A : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      Fin 5 → Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    ∀ d : LinearMap.ker (twoRowRelationMap (A m)),
      ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m e =
            (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) ∧
          let S := universalFlatCubicSyzygySubmodule hflat u hu
          (⟨S.mkQ e, ⟨e, rfl⟩⟩ : LinearMap.range S.mkQ) ∈
            m.asIdeal •
              (⊤ : Submodule (FlatOperatorAlgebra hflat)
                (LinearMap.range S.mkQ))

/-- The weakest range-fiber target needed by interpolation: at each maximal
residue there is some three-dimensional candidate space which survives the
canonical quotient obstruction.  This permits saturated or divided local
relations without requiring the full pointwise cofactor kernel to lift. -/
def HasUniversalFlatCubicThreeDimensionalRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    ∃ D : Submodule (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      3 ≤ Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal) D ∧
        ∀ d : D,
          ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
            maximalResidueVector m e =
                (d : Fin 5 →
                  FlatOperatorAlgebra hflat ⧸ m.asIdeal) ∧
              let S := universalFlatCubicSyzygySubmodule hflat u hu
              (⟨S.mkQ e, ⟨e, rfl⟩⟩ : LinearMap.range S.mkQ) ∈
                m.asIdeal •
                  (⊤ : Submodule (FlatOperatorAlgebra hflat)
                    (LinearMap.range S.mkQ))

/-- Canonical quotient range-fiber exactness implies honest nonisotropic
universal cubic-syzygy residues. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_rangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (A : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      Fin 5 → Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
    (hfiber : HasUniversalFlatCubicTwoRowRangeFiberExactness
      hu hflat A) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let S := universalFlatCubicSyzygySubmodule hflat u hu
  let T := S.mkQ
  have hker : LinearMap.ker T ≤ S := by
    dsimp only [T]
    rw [Submodule.ker_mkQ]
  have hA : ∀ d : LinearMap.ker (twoRowRelationMap (A m)),
      ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m e =
            (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) ∧
          (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
            m.asIdeal •
              (⊤ : Submodule (FlatOperatorAlgebra hflat)
                (LinearMap.range T)) := by
    simpa only [S, T] using hfiber m
  letI := moduleFlatOperatorAlgebraCommRingPath hflat
    (inst := Submodule.Quotient.module S)
  exact
    exists_nonisotropic_mem_residueSpan_of_kernel_le_of_twoRow_rangeFiberLifts
      T S hker m (two_ne_zero_flatOperatorMaximalResidue m) (A m) hA

/-- A three-dimensional canonical range-fiber candidate at every maximal
residue is already enough for the universal nonisotropy endpoint. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_threeDimensionalRangeFiber
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hfiber : HasUniversalFlatCubicThreeDimensionalRangeFiberExactness
      hu hflat) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let S := universalFlatCubicSyzygySubmodule hflat u hu
  let T := S.mkQ
  have hker : LinearMap.ker T ≤ S := by
    dsimp only [T]
    rw [Submodule.ker_mkQ]
  obtain ⟨D, hDdim, hD⟩ := hfiber m
  have hD' : ∀ d : D,
      ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m e =
            (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) ∧
          (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
            m.asIdeal •
              (⊤ : Submodule (FlatOperatorAlgebra hflat)
                (LinearMap.range T)) := by
    simpa only [S, T] using hD
  letI := moduleFlatOperatorAlgebraCommRingPath hflat
    (inst := Submodule.Quotient.module S)
  exact exists_nonisotropic_mem_residueSpan_of_candidate_rangeFiberLifts
    T S hker m (two_ne_zero_flatOperatorMaximalResidue m)
      D hDdim hD'

/-- Canonical quotient range-fiber exactness directly supplies flat
interpolation data. -/
def flatSyzygyInterpolationData_of_rangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (A : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      Fin 5 → Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
    (hfiber : HasUniversalFlatCubicTwoRowRangeFiberExactness
      hu hflat A) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues hu ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_rangeFiberExactness
      hu hflat A hfiber)

/-- The three-dimensional candidate-space formulation directly constructs
flat interpolation data. -/
def flatSyzygyInterpolationData_of_threeDimensionalRangeFiber
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hfiber : HasUniversalFlatCubicThreeDimensionalRangeFiberExactness
      hu hflat) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues hu ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_threeDimensionalRangeFiber
      hu hflat hfiber)

end TernarySextic
