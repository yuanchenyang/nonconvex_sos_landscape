import TernarySextic.TernarySexticProof.BinaryFlatSaturatedSyzygyUniversal
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationEvaluatedBounds
import TernarySextic.TernarySexticProof.FlatLefschetz55InterpolationSyzygies
import TernarySextic.TernarySexticProof.HessianNullUniversalResidues
import TernarySextic.TernarySexticProof.SmallApolarGrowthMacaulay

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! # Linear-syzygy residues in the binary flat `(3,3)` branch

The five factor cubics have at least three honest linear syzygies in the
Hilbert `(3,3)` branch.  Unlike the cubic cofactor relations, reductions of
these syzygies are unconditionally members of the universal flat module.
Thus it remains only to rule out simultaneous vanishing of all three
syzygies in any maximal residue.  This file packages that reduction without
any saturation or global lifting hypothesis.

The final local bound is deliberately retained as a hypothesis: it does not
follow from a gcd-free squarefree binary complete-intersection presentation
alone.  For example, with `e = z`, `g = x*y*(x+y)`, and the residue at
`x = z = 0`, the five cubics
`z*x^2, x*z^2, z^3, z*y*(x+y), x*y*(x+y)` have the three relations
`z*u₀-x*u₁`, `z*u₁-x*u₂`, and `z*u₄-x*u₃`; all their coefficients vanish at
that residue.  Any unconditional use of this route must therefore exploit
additional FOCP/SOCP structure.
-/

/-- In the Hilbert `(3,3)` branch the five factor cubics have at least three
honest global linear syzygies. -/
theorem three_le_finrank_factorLinearSyzygyKernel_of_hilbert_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    3 ≤ Module.finrank ℝ
      (LinearMap.ker (factorLinearSyzygyMap u hu)) := by
  let T := factorLinearSyzygyMap u hu
  change 3 ≤ Module.finrank ℝ (LinearMap.ker T)
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 12 := by
    have hrangeLe : LinearMap.range T ≤
        leftApolarKernel (residualFunctional B p u) 4 2 := by
      exact factorLinearSyzygyMap_range_le_quarticApolarKernel hu hfocp
    have hK4 : Module.finrank ℝ
        (leftApolarKernel (residualFunctional B p u) 4 2) = 12 := by
      have hdim := finrank_quarticApolarKernel_add_hilbertValue_two
        (residualFunctional B p u)
      omega
    exact (Submodule.finrank_mono hrangeLe).trans_eq hK4
  have hrankNullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain] at hrankNullity
  omega

/-- Honest linear syzygies whose five flat coefficients all lie in one
maximal ideal, equivalently those which vanish in the corresponding
residue.  Defining this before forming the quotient avoids any quotient
instance ambiguity. -/
def invisibleFlatLinearSyzygiesAt
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (LinearMap.ker (factorLinearSyzygyMap u hu)) where
  carrier := {s | ∀ i : Fin 5,
    flatRhoOne hflat ((s : Fin 5 → Form 1) i) ∈ m.asIdeal}
  zero_mem' := by
    intro i
    change flatRhoOne hflat 0 ∈ m.asIdeal
    rw [map_zero]
    exact m.asIdeal.zero_mem
  add_mem' := by
    intro s t hs ht i
    change flatRhoOne hflat
      ((s : Fin 5 → Form 1) i + (t : Fin 5 → Form 1) i) ∈ m.asIdeal
    rw [map_add]
    exact m.asIdeal.add_mem (hs i) (ht i)
  smul_mem' := by
    intro r s hs i
    change flatRhoOne hflat (r • (s : Fin 5 → Form 1) i) ∈ m.asIdeal
    rw [map_smul]
    simpa [Algebra.smul_def] using
      m.asIdeal.mul_mem_left (algebraMap ℝ (FlatOperatorAlgebra hflat) r)
        (hs i)

/-- A local bound of two on the invisible linear syzygies forces some
honest linear syzygy to remain visible in that residue. -/
theorem exists_maximalResidueLinearSyzygyEvaluation_ne_zero
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (hglobal : 3 ≤ Module.finrank ℝ
      (LinearMap.ker (factorLinearSyzygyMap u hu)))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hlocal : Module.finrank ℝ
      (invisibleFlatLinearSyzygiesAt hflat u hu m) ≤ 2) :
    ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
      maximalResidueVector m
        (flatRhoOneVector hflat (s : Fin 5 → Form 1)) ≠ 0 := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided := Ideal.instIsTwoSided m.asIdeal
  have hnotTop : invisibleFlatLinearSyzygiesAt hflat u hu m ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ
        (LinearMap.ker (factorLinearSyzygyMap u hu)) ≤ 2 := by
      rw [htop] at hlocal
      simpa only [finrank_top] using hlocal
    omega
  obtain ⟨s, _hsTop, hsNotInvisible⟩ :=
    SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hnotTop)
  refine ⟨s, ?_⟩
  intro hzero
  apply hsNotInvisible
  intro i
  have hi := congrFun hzero i
  exact (@Ideal.Quotient.eq_zero_iff_mem
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
    (flatRhoOne hflat ((s : Fin 5 → Form 1) i)) twoSided).mp hi

/-- The exact local statement needed by the linear-syzygy bypass: in every
maximal residue, at most two dimensions of the global linear-syzygy space
vanish. -/
def HasAtMostTwoInvisibleFlatLinearSyzygies
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    Module.finrank ℝ
      (invisibleFlatLinearSyzygiesAt hflat u hu m) ≤ 2

/-- Three global linear syzygies and the local invisibility bound give a
nonzero honestly universal class in every maximal residue. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_linearSyzygyKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hglobal : 3 ≤ Module.finrank ℝ
      (LinearMap.ker (factorLinearSyzygyMap u hu)))
    (hlocal : HasAtMostTwoInvisibleFlatLinearSyzygies hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨s, hsne⟩ :=
    exists_maximalResidueLinearSyzygyEvaluation_ne_zero
      hflat u hu hglobal m (hlocal m)
  let c : Fin 5 → FlatOperatorAlgebra hflat :=
    flatRhoOneVector hflat (s : Fin 5 → Form 1)
  have hc : c ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
    apply flatRhoOneVector_mem_universal_of_linearSyzygy hu hflat
    rw [LinearMap.mem_ker]
    change factorLinearSyzygyMap u hu (s : Fin 5 → Form 1) = 0
    exact s.property
  refine ⟨maximalResidueVector m c, ?_, ?_⟩
  · apply Submodule.subset_span
    exact ⟨⟨c, hc⟩, rfl⟩
  · exact hsne

/-- Hilbert `(3,3)` specialization of the linear-syzygy endpoint. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_hilbert_three_linearSyzygies
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hlocal : HasAtMostTwoInvisibleFlatLinearSyzygies hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
  hasNonzeroUniversalFlatCubicSyzygyResidues_of_linearSyzygyKernel
    hu ell hflat
      (three_le_finrank_factorLinearSyzygyKernel_of_hilbert_three
        hu hfocp h2) hlocal

end TernarySextic
