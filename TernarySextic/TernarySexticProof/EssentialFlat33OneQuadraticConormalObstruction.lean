import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedQuadraticRowCokernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The exact one-relation obstruction in essential flat `(3,3)`

The full augmented-row correction condition asks that every invisible row
error can be corrected.  The rank-three endpoint uses much less: at each
maximal residue, the kernel of the augmented quadratic row map merely has to
contain one vector whose first five coordinates remain visible.

This file isolates that exact kernel-visibility condition and proves that it
is equivalent to `HasEssentialFlat33OneQuadraticConormalLift`.  Thus the
remaining obstruction is not the whole row cokernel; it is the possible
containment of the augmented quadratic kernel in the subspace on which all
five factor coordinates vanish at the selected residue. -/

/-- A visible vector in the exact augmented quadratic kernel at every
maximal residue.  Only the first five (factor) coordinates are tested. -/
def HasEssentialFlat33VisibleAugmentedQuadraticKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowError a s f g = 0 ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0

/-- The exact bad event at one maximal component: every augmented quadratic
kernel vector has invisible factor coordinates. -/
def EssentialFlat33OneQuadraticConormalObstructionAt
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) : Prop :=
  ∀ (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
    essentialFlat33AugmentedQuadraticRowError a s f g = 0 →
      maximalResidueVector m (flatRhoTwoVector hflat f) = 0

/-- Kernel visibility is exactly the absence of the pointwise obstruction. -/
theorem visibleAugmentedQuadraticKernel_iff_no_obstruction
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33VisibleAugmentedQuadraticKernel
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        ¬ EssentialFlat33OneQuadraticConormalObstructionAt a s m := by
  constructor
  · intro hvis m hbad
    obtain ⟨f, g, hrow, hvis⟩ := hvis m
    exact hvis (hbad f g hrow)
  · intro hno m
    by_contra hnone
    apply hno m
    intro f g hrow
    by_contra hvis
    exact hnone ⟨f, g, hrow, hvis⟩

/-- A single lifted conormal relation is precisely a visible vector in the
exact augmented quadratic kernel. -/
theorem oneQuadraticConormalLift_iff_visibleAugmentedQuadraticKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33OneQuadraticConormalLift (hflat := hflat) a s ↔
      HasEssentialFlat33VisibleAugmentedQuadraticKernel
        (hflat := hflat) a s := by
  constructor
  · intro hlift m
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    obtain ⟨c, _b, hcne, _hrelation, f, g, hf, _hg, haug⟩ := hlift m
    refine ⟨f, g, ?_, ?_⟩
    · funext j
      exact sub_eq_zero.mpr (haug j)
    · intro hzero
      apply hcne
      funext i
      have hi := congrFun hzero i
      exact (hf i).symm.trans hi
  · intro hvis m
    letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
      instCommRingFlatOperatorAlgebra hflat
    letI twoSided : m.asIdeal.IsTwoSided :=
      Ideal.instIsTwoSided m.asIdeal
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    let qm := @Ideal.Quotient.mk
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
    obtain ⟨f, g, hrow, hfvis⟩ := hvis m
    let c : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
      maximalResidueVector m (flatRhoTwoVector hflat f)
    let b : Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
      fun k ↦ flatMaximalResidueQuotientMk hflat m
        (flatRhoTwo hflat (g k))
    refine ⟨c, b, hfvis, ?_, f, g, ?_, ?_, ?_⟩
    · intro j
      have hj : essentialFlat33AugmentedQuadraticRowError a s f g j = 0 := by
        simpa using congrFun hrow j
      have hj' := congrArg
        (fun r : Form 3 ↦ qm (flatRhoThree hflat r)) hj
      simp only [essentialFlat33AugmentedQuadraticRowError, map_sub,
        map_sum, flatRhoThree_formMul, map_mul, map_zero] at hj'
      change ( ∑ i : Fin 5,
          c i * essentialFlat33MaximalResidueFactorColumns a m i j) -
        (∑ k : Fin 2,
          b k * essentialFlat33MaximalResidueHilbertBurchColumns s m k j) =
        0 at hj'
      exact sub_eq_zero.mp hj'
    · intro i
      rfl
    · intro k
      rfl
    · intro j
      exact sub_eq_zero.mp (congrFun hrow j)

/-- Consequently the one-relation lifting condition is exactly the absence
of the strictly pointwise kernel-containment obstruction, rather than
vanishing of the full augmented row cokernel. -/
theorem oneQuadraticConormalLift_iff_no_pointwiseKernelObstruction
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33OneQuadraticConormalLift (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        ¬ EssentialFlat33OneQuadraticConormalObstructionAt a s m := by
  rw [oneQuadraticConormalLift_iff_visibleAugmentedQuadraticKernel,
    visibleAugmentedQuadraticKernel_iff_no_obstruction]

end TernarySextic
