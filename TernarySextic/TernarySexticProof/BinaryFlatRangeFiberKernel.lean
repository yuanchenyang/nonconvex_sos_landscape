import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationUniversal
import TernarySextic.TernarySexticProof.QuadraticPairLocalRelations
import TernarySextic.TernarySexticProof.RangeFiberLifting

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The honest kernel in a maximal residue fiber

Reduction modulo a maximal ideal need not preserve the kernel of a linear
map.  The right replacement is the range-fiber obstruction: a residue vector
comes from the reduction of an exact kernel vector precisely when one (and
hence every) lift has image in the maximal-ideal multiple of the range.

This formulation is useful in the rank-drop fibers of the binary complete
intersections.  It separates the formal right-exactness argument from the
remaining local calculation which puts a sufficiently large candidate
subspace in the obstruction kernel. -/

/-- A residue vector belongs to the span of reductions of the exact kernel
if and only if it has a lift whose image is in the maximal-ideal multiple of
the range.

The reverse implication is the elementary range-fiber correction theorem:
subtract an `m`-valued preimage of the lifted image.  The forward implication
uses that every member of `residueSpanOfSubmodule` has one honest global
lift, including residue-field linear combinations of reductions. -/
theorem mem_residueSpan_ker_iff_exists_rangeFiberLift
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (m : MaximalSpectrum R)
    (d : Fin 5 → R ⧸ m.asIdeal) :
    d ∈ residueSpanOfSubmodule (LinearMap.ker T) m ↔
      ∃ e : Fin 5 → R,
        maximalResidueVector m e = d ∧
          (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
            m.asIdeal • (⊤ : Submodule R (LinearMap.range T)) := by
  constructor
  · intro hd
    obtain ⟨e, heKernel, heResidue⟩ :=
      exists_mem_submodule_same_residue_of_mem_residueSpan
        (LinearMap.ker T) m d hd
    refine ⟨e, heResidue, ?_⟩
    have heZero : T e = 0 := LinearMap.mem_ker.mp heKernel
    have hRangeZero :
        (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) = 0 := by
      apply Subtype.ext
      exact heZero
    rw [hRangeZero]
    exact Submodule.zero_mem _
  · rintro ⟨e, heResidue, heRange⟩
    obtain ⟨k, hkKernel, hkResidue⟩ :=
      exists_exact_kernel_same_residue_of_range_mem_maximal_smul
        T m e heRange
    have hkSpan : maximalResidueVector m k ∈
        residueSpanOfSubmodule (LinearMap.ker T) m := by
      apply Submodule.subset_span
      refine ⟨⟨k, ?_⟩, rfl⟩
      exact LinearMap.mem_ker.mpr hkKernel
    rw [hkResidue, heResidue] at hkSpan
    exact hkSpan

/-- A convenient subspace form of the range-fiber criterion.  Any candidate
residue subspace whose vectors have vanishing range-fiber obstruction is
contained in the honest residue span of the global kernel. -/
theorem residueSubspace_le_residueSpan_ker_of_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (m : MaximalSpectrum R)
    (D : Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal))
    (hD : ∀ d : D,
      ∃ e : Fin 5 → R,
        maximalResidueVector m e = (d : Fin 5 → R ⧸ m.asIdeal) ∧
          (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
            m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) :
    D ≤ residueSpanOfSubmodule (LinearMap.ker T) m := by
  intro d hd
  apply (mem_residueSpan_ker_iff_exists_rangeFiberLift T m d).2
  exact hD ⟨d, hd⟩

/-- Five coordinates subject to two residue-field equations leave a
three-dimensional candidate space.  If those two-row relations have
vanishing range-fiber obstruction, the *honest* residue span of exact global
kernel vectors also has dimension at least three.

This is deliberately phrased with the obstruction-lifting hypothesis.  At a
rank-drop point, membership in the pointwise two-row kernel alone does not
imply that hypothesis. -/
theorem three_le_finrank_residueSpan_ker_of_twoRow_rangeFiberLifts
    {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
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
          (residueSpanOfSubmodule (LinearMap.ker T) m) := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  intro A hA
  let D := LinearMap.ker (twoRowRelationMap A)
  have hle : D ≤ residueSpanOfSubmodule (LinearMap.ker T) m :=
    residueSubspace_le_residueSpan_ker_of_rangeFiberLifts T m D hA
  exact (finrank_ker_twoRowRelationMap_ge_three A).trans
    (Submodule.finrank_mono hle)

end TernarySextic
