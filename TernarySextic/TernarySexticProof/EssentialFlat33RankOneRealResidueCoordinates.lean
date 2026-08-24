import TernarySextic.TernarySexticProof.EssentialFlat33ResidueRankOneCoordinates
import TernarySextic.TernarySexticProof.RealResidue

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Real coordinates for an augmented rank-one residue matrix

At a real maximal component every residue-field scalar has a real lift.  Thus
the common-direction normal form of a rank-one `3 x 7` augmented matrix can
be expressed entirely by real coefficient vectors.  Keeping the kernel
equation over the residue field makes this normalization directly usable for
constructing local augmented relations from real factor coefficients.
-/

/-- Embed five real factor coefficients in the first five entries of an
augmented seven-coordinate vector, with zero Hilbert--Burch entries. -/
def realFactorCoefficientEmbedding
    {K : Type*} [Semiring K] [Algebra ℝ K]
    (c : Fin 5 → ℝ) : Fin 7 → K :=
  ![algebraMap ℝ K (c 0), algebraMap ℝ K (c 1),
    algebraMap ℝ K (c 2), algebraMap ℝ K (c 3),
    algebraMap ℝ K (c 4), 0, 0]

/-- Real-scalar version of the rank-one augmented-column normalization. -/
theorem exists_real_rankOne_essentialFlat33MaximalResidueAugmentedCoordinates
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (sevenColumnThreeRowRelationMap
            (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 1 →
      ∃ (beta : Fin 7 → ℝ) (q : Fin 3 → ℝ),
        q ≠ 0 ∧
        (∀ i j,
          essentialFlat33MaximalResidueAugmentedColumns a s m i j =
            algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
              (beta i * q j)) ∧
        (∀ z : Fin 7 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
          sevenColumnThreeRowRelationMap
              (essentialFlat33MaximalResidueAugmentedColumns a s m) z = 0 ↔
            ∑ i : Fin 7,
              z i * algebraMap ℝ
                (FlatOperatorAlgebra hflat ⧸ m.asIdeal) (beta i) = 0) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  intro hrank
  obtain ⟨betaK, qK, hqK, hshape, hkernel⟩ :=
    exists_rankOne_essentialFlat33MaximalResidueAugmentedCoordinates
      a s m hrank
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  have hsurj := algebraMap_surjective_of_finrank_eq_one hresidue
  choose beta hbeta using fun i : Fin 7 ↦ hsurj (betaK i)
  choose q hq using fun j : Fin 3 ↦ hsurj (qK j)
  have hqNe : q ≠ 0 := by
    intro hzero
    apply hqK
    funext j
    rw [← hq j]
    simp [hzero]
  refine ⟨beta, q, hqNe, ?_, ?_⟩
  · intro i j
    rw [hshape i j, ← hbeta i, ← hq j, map_mul]
  · intro z
    simpa only [hbeta] using hkernel z

/-- After choosing a linear representative of the unit, the five factor
columns split into their common rank-one residue direction and entries in
the maximal linear plane. -/
theorem exists_rankOne_essentialFlat33_factorColumn_head_tail_decomposition
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (x : Form 1) (hx : flatRhoOne hflat x = 1)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (LinearMap.range
            (sevenColumnThreeRowRelationMap
              (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 1) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    ∃ (alpha : Fin 5 → ℝ) (q : Fin 3 → ℝ)
        (w : Fin 5 → Fin 3 → Form 1),
      q ≠ 0 ∧
      (∀ i j, a i j = (alpha i * q j) • x + w i j) ∧
      (∀ i j, w i j ∈
        (maximalIdealRealSubmodule m).comap (flatRhoOne hflat)) ∧
      (∀ c : Fin 5 → ℝ,
        (∑ i : Fin 5, c i * alpha i) = 0 →
          sevenColumnThreeRowRelationMap
              (essentialFlat33MaximalResidueAugmentedColumns a s m)
              (realFactorCoefficientEmbedding c) = 0) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  obtain ⟨beta, q, hq, hshape, hkernel⟩ :=
    exists_real_rankOne_essentialFlat33MaximalResidueAugmentedCoordinates
      a s m hreal hrank
  let alpha : Fin 5 → ℝ := fun i ↦ beta (factorColumnEmbedding i)
  let w : Fin 5 → Fin 3 → Form 1 := fun i j ↦
    a i j - (alpha i * q j) • x
  refine ⟨alpha, q, w, hq, ?_, ?_, ?_⟩
  · intro i j
    simp [w]
  · intro i j
    change flatRhoOne hflat (w i j) ∈ m.asIdeal
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp
    change maximalResidueFlatRhoOne m (w i j) = 0
    have hij := hshape (factorColumnEmbedding i) j
    change maximalResidueFlatRhoOne m
        (essentialFlat33AugmentedColumns a s (factorColumnEmbedding i) j) =
      algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (alpha i * q j) at hij
    have hij' : maximalResidueFlatRhoOne m (a i j) =
        algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (alpha i * q j) := by
      fin_cases i <;> exact hij
    change Submodule.Quotient.mk (p := m.asIdeal)
        (flatRhoOne hflat (a i j - (alpha i * q j) • x)) = 0
    rw [map_sub, map_smul, hx]
    change maximalResidueFlatRhoOne m (a i j) -
      algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (alpha i * q j) = 0
    exact sub_eq_zero.mpr hij'
  · intro c hc
    apply (hkernel (realFactorCoefficientEmbedding c)).mpr
    simpa [realFactorCoefficientEmbedding, alpha, factorColumnEmbedding,
      Fin.sum_univ_succ, Fin.sum_univ_five] using
      congrArg (algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)) hc

end TernarySextic
