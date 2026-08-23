import TernarySextic.TernarySexticProof.HessianNullExactSyzygy
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationCore
import TernarySextic.TernarySexticProof.MaximalIdealSelectors
import Mathlib.RingTheory.Artinian.Module

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Strict nonisotropy after passage to maximal residues

Hessian strictness says that a nonzero universal cubic-syzygy class cannot
have zero coordinate sum of squares in the flat operator algebra.  This file
shows that the same anisotropy persists after reduction at every maximal
ideal.  A selector-supported lift of an isotropic residue vector has
nilpotent coordinate sum of squares.  Taking a last nonzero power of that
nilpotent scalar produces a nonzero global class with zero sum of squares.
-/

@[simp] private theorem flatMaximalResidueQuotientMk_mul_strictness
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (r s : FlatOperatorAlgebra hflat) :
    flatMaximalResidueQuotientMk hflat m (r * s) =
      flatMaximalResidueQuotientMk hflat m r *
        flatMaximalResidueQuotientMk hflat m s := rfl

/-- At a symmetric SOCP, every nonzero vector in an honest universal
cubic-syzygy residue span is nonisotropic. -/
theorem coefficientSumSq_ne_zero_of_nonzero_mem_universalResidueSpan
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
    (hd : d ∈ residueSpanOfSubmodule
      (universalFlatCubicSyzygySubmodule hflat u hu) m)
    (hdne : d ≠ 0) :
    coefficientSumSq d ≠ 0 := by
  classical
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI fieldm : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let S := universalFlatCubicSyzygySubmodule hflat u hu
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  letI finiteMaximalIdeals : Finite
      {I : Ideal (FlatOperatorAlgebra hflat) // I.IsMaximal} :=
    (@IsArtinianRing.setOf_isMaximal_finite
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat).toCommSemiring
      artinianR).to_subtype
  letI : Finite (MaximalSpectrum (FlatOperatorAlgebra hflat)) :=
    @Finite.of_equiv
      (MaximalSpectrum (FlatOperatorAlgebra hflat))
      {I : Ideal (FlatOperatorAlgebra hflat) // I.IsMaximal}
      finiteMaximalIdeals
      (@MaximalSpectrum.equivSubtype
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat).toCommSemiring).symm
  have hraw : ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
      e ∈ S ∧ maximalResidueVector m e = d :=
    exists_mem_submodule_same_residue_of_mem_residueSpan S m d hd
  obtain ⟨e, heS, heResidue, heOff⟩ :=
    exists_selector_supported_lift S m d hraw
  have hene : e ≠ 0 := by
    intro he
    apply hdne
    rw [← heResidue, he]
    rfl
  intro hdIsotropic
  let z : FlatOperatorAlgebra hflat := coefficientSumSq e
  have hzMaximal : ∀ m' : MaximalSpectrum (FlatOperatorAlgebra hflat),
      z ∈ m'.asIdeal := by
    intro m'
    by_cases hmm' : m' = m
    · subst m'
      change coefficientSumSq e ∈ m.asIdeal
      apply (Submodule.Quotient.mk_eq_zero m.asIdeal).mp
      calc
        flatMaximalResidueQuotientMk hflat m (coefficientSumSq e) =
            coefficientSumSq (maximalResidueVector m e) := by
          simp only [coefficientSumSq, map_sum, maximalResidueVector,
            pow_two]
          apply Finset.sum_congr rfl
          intro i _hi
          exact flatMaximalResidueQuotientMk_mul_strictness m (e i) (e i)
        _ = coefficientSumSq d := by rw [heResidue]
        _ = 0 := hdIsotropic
    · change coefficientSumSq e ∈ m'.asIdeal
      exact Submodule.sum_mem m'.asIdeal fun i _hi ↦
        m'.asIdeal.mul_mem_left (e i) (heOff m' hmm' i)
  have hzNilpotent : IsNilpotent z :=
      nilpotent_iff_mem_prime.mpr (by
    intro P hP
    let mP : MaximalSpectrum (FlatOperatorAlgebra hflat) :=
      ⟨P, (@IsArtinianRing.isPrime_iff_isMaximal
        (FlatOperatorAlgebra hflat) commRingR artinianR P).mp hP⟩
    exact hzMaximal mP)
  obtain ⟨n, hn⟩ := hzNilpotent
  have hex : ∃ N : ℕ, (fun i ↦ z ^ N * e i) = 0 := by
    refine ⟨n, ?_⟩
    funext i
    change z ^ n * e i = 0
    rw [hn]
    exact commRingR.zero_mul (e i)
  let N := Nat.find hex
  have hN : (fun i ↦ z ^ N * e i) = 0 := Nat.find_spec hex
  have hNpos : 0 < N := by
    by_contra hNzero
    have hNzero' : N = 0 := Nat.eq_zero_of_not_pos hNzero
    apply hene
    funext i
    have hi := congrFun hN i
    change z ^ N * e i = 0 at hi
    rw [hNzero', pow_zero] at hi
    simpa only [commRingR.one_mul] using hi
  let k := N - 1
  have hkN : k + 1 = N := by
    dsimp [k]
    omega
  have hklt : k < N := by omega
  have hkNonzero : (fun i ↦ z ^ k * e i) ≠ 0 := by
    change ¬ (fun i ↦ z ^ k * e i) = 0
    change k < Nat.find hex at hklt
    exact Nat.find_min hex hklt
  have hkill : (fun i ↦ z ^ (k + 1) * e i) = 0 := by
    rw [hkN]
    exact hN
  have hzPowSuccSucc : z ^ (k + 2) = 0 := by
    calc
      z ^ (k + 2) = z ^ (k + 1) * z := by
        exact pow_succ z (k + 1)
      _ = z ^ (k + 1) * coefficientSumSq e := by rfl
      _ = ∑ i : Fin 5, (z ^ (k + 1) * e i) * e i := by
        rw [coefficientSumSq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        rw [pow_two]
        exact (commRingR.mul_assoc _ _ _).symm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _hi
        have hi := congrFun hkill i
        change z ^ (k + 1) * e i = 0 at hi
        rw [hi]
        exact commRingR.zero_mul (e i)
  have hanisotropic : ∀ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ S → c ≠ 0 → coefficientSumSq c ≠ 0 := by
    intro c hcS hcne
    apply coefficientSumSq_ne_zero_of_nonzero_flatCubicSyzygyClass
      hB hu hsocp ell hflat c
    · have hcOne := hcS (1 : FlatOperatorAlgebra hflat)
      simpa [S] using hcOne
    · exact hcne
  have hsumSq_mul (r : FlatOperatorAlgebra hflat)
      (x : Fin 5 → FlatOperatorAlgebra hflat) :
      coefficientSumSq (fun i ↦ r * x i) =
        r ^ 2 * coefficientSumSq x := by
    rw [coefficientSumSq, coefficientSumSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [pow_two, pow_two]
    calc
      (r * x i) * (r * x i) = r * (x i * r) * x i := by
        simp only [commRingR.mul_assoc]
      _ = r * (r * x i) * x i := by
        rw [commRingR.mul_comm (x i) r]
      _ = (r * r) * (x i * x i) := by
        simp only [commRingR.mul_assoc]
  by_cases hkZero : k = 0
  · obtain ⟨i, hdi⟩ := Function.ne_iff.mp hdne
    let c : Fin 5 → FlatOperatorAlgebra hflat := fun j ↦ e i * e j
    have hcS : c ∈ S := by
      simpa only [c, Pi.smul_apply, smul_eq_mul] using S.smul_mem (e i) heS
    have hcne : c ≠ 0 := by
      intro hc
      have hci := congrFun hc i
      change e i * e i = 0 at hci
      have hmapped := congrArg
        (flatMaximalResidueQuotientMk hflat m) hci
      have hei : flatMaximalResidueQuotientMk hflat m (e i) = d i := by
        simpa [maximalResidueVector] using congrFun heResidue i
      rw [flatMaximalResidueQuotientMk_mul_strictness, hei,
        map_zero] at hmapped
      exact hdi (mul_self_eq_zero.mp hmapped)
    have hczero : coefficientSumSq c = 0 := by
      have hze : (fun j ↦ z * e j) = 0 := by
        simpa [hkZero] using hkill
      have hzei := congrFun hze i
      change z * e i = 0 at hzei
      calc
        coefficientSumSq c = (e i) ^ 2 * coefficientSumSq e :=
          hsumSq_mul (e i) e
        _ = (e i) ^ 2 * z := by rfl
        _ = e i * (z * e i) := by
          rw [pow_two]
          calc
            e i * e i * z = e i * (e i * z) :=
              commRingR.mul_assoc _ _ _
            _ = e i * (z * e i) := by
              rw [commRingR.mul_comm (e i) z]
        _ = 0 := by
          rw [hzei]
          exact commRingR.mul_zero (e i)
    exact (hanisotropic c hcS hcne) hczero
  · let c : Fin 5 → FlatOperatorAlgebra hflat :=
      fun i ↦ z ^ k * e i
    have hcS : c ∈ S := by
      simpa only [c, Pi.smul_apply, smul_eq_mul] using S.smul_mem (z ^ k) heS
    have hczero : coefficientSumSq c = 0 := by
      have hexponents : k + 2 ≤ 2 * k + 1 := by omega
      have hzLarge : z ^ (2 * k + 1) = 0 :=
        pow_eq_zero_of_le hexponents hzPowSuccSucc
      calc
        coefficientSumSq c = (z ^ k) ^ 2 * coefficientSumSq e :=
          hsumSq_mul (z ^ k) e
        _ = (z ^ k) ^ 2 * z := by rfl
        _ = z ^ (2 * k + 1) := by
          rw [← pow_mul]
          calc
            z ^ (k * 2) * z = z ^ (k * 2 + 1) :=
              (pow_succ z (k * 2)).symm
            _ = z ^ (2 * k + 1) := by
              congr 1
              omega
        _ = 0 := hzLarge
    exact (hanisotropic c hcS hkNonzero) hczero

/-- The faithful algebraic endpoint below Hessian strictness: every maximal
residue sees some nonzero honest universal cubic-syzygy class. -/
def HasNonzeroUniversalFlatCubicSyzygyResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧
        d ≠ 0

/-- At a symmetric SOCP, mere nonvanishing of the honest universal residue
span automatically upgrades to the nonisotropy required by interpolation. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues
      hu ell hflat) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨d, hd, hdne⟩ := hnonzero m
  exact ⟨d, hd,
    coefficientSumSq_ne_zero_of_nonzero_mem_universalResidueSpan
      hB hu hsocp ell hflat m d hd hdne⟩

end TernarySextic
