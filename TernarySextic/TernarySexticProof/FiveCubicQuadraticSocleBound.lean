import TernarySextic.TernarySexticProof.ApolarHilbertBurch44Common
import TernarySextic.TernarySexticProof.FiveCubicQuadraticSyzygyDefect

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

/-! # The quadratic socle of a five-plane of cubics

For a cubic subspace `L`, its quadratic socle consists of the quadrics whose
three linear multiples all lie in `L`.  If `L` is a five-plane without a
common linear factor, this socle has dimension at most one.  Indeed, two
independent socle quadrics either have six independent linear multiples, or
share a linear factor and have five.  The former cannot fit in `L`; in the
latter case their multiples fill `L` and give it a common factor.

This is the geometric half of the five-cubic defect balance.  The remaining
homological half must compare the prolongation kernel *modulo new quadratic
syzygies* with this socle; no assertion that the raw prolongation kernel maps
to the socle is made here.
-/

/-- Quadrics all of whose linear multiples lie in a fixed cubic subspace. -/
def cubicSpaceQuadraticSocle (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Form 2) where
  carrier := {q | ∀ ell : Form 1, formMul q ell ∈ L}
  zero_mem' := by
    intro ell
    simp
  add_mem' := by
    intro q s hq hs ell
    rw [formMul_add_left]
    exact L.add_mem (hq ell) (hs ell)
  smul_mem' := by
    intro c q hq ell
    rw [formMul_smul_left]
    exact L.smul_mem c (hq ell)

theorem mem_cubicSpaceQuadraticSocle_iff
    {L : Submodule ℝ (Form 3)} {q : Form 2} :
    q ∈ cubicSpaceQuadraticSocle L ↔
      ∀ ell : Form 1, formMul q ell ∈ L := Iff.rfl

/-- The linear products of two displayed socle quadrics lie in the cubic
space. -/
theorem range_quadraticPairProductMap_le_of_mem_cubicSpaceQuadraticSocle
    (L : Submodule ℝ (Form 3)) (q : Fin 2 → Form 2)
    (hq : ∀ i : Fin 2, q i ∈ cubicSpaceQuadraticSocle L) :
    LinearMap.range (quadraticPairProductMap q) ≤ L := by
  rintro _ ⟨a, rfl⟩
  exact L.add_mem (hq 0 (a 0)) (hq 1 (a 1))

/-- A five-dimensional cubic space without a common projective linear factor
has at most a one-dimensional quadratic socle. -/
theorem finrank_cubicSpaceQuadraticSocle_le_one_of_noCommonLinearFactor
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L) :
    Module.finrank ℝ (cubicSpaceQuadraticSocle L) ≤ 1 := by
  by_contra hnot
  have htwo : 2 ≤ Module.finrank ℝ (cubicSpaceQuadraticSocle L) := by
    omega
  obtain ⟨qb, hqb⟩ := exists_linearIndependent_of_le_finrank htwo
  let q : Fin 2 → Form 2 := fun i ↦ (qb i).1
  have hqLI : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcSocle : ∑ j : Fin 2, c j • qb j = 0 := by
      apply Subtype.ext
      simpa [q] using hc
    exact (Fintype.linearIndependent_iff (R := ℝ) (v := qb)).mp
      hqb c hcSocle i
  have hqSocle : ∀ i : Fin 2, q i ∈ cubicSpaceQuadraticSocle L :=
    fun i ↦ (qb i).2
  have hrangeLe : LinearMap.range (quadraticPairProductMap q) ≤ L :=
    range_quadraticPairProductMap_le_of_mem_cubicSpaceQuadraticSocle
      L q hqSocle
  by_cases hpair : QuadraticPairHasCommonLinearFactor q
  · obtain ⟨ell, hell, a, hqa⟩ := hpair
    have haLI : LinearIndependent ℝ a :=
      linearPairCofactors_linearIndependent_of_factor hqLI hqa
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (quadraticPairProductMap q)) = 5 :=
      finrank_range_quadraticPairProductMap_of_commonFactor hell haLI hqa
    have hrangeEq : LinearMap.range (quadraticPairProductMap q) = L := by
      apply Submodule.eq_of_le_of_finrank_eq hrangeLe
      rw [hrangeDim, hL]
    apply hnoCommon
    refine ⟨ell, hell, ?_⟩
    intro f hf
    have hfRange : f ∈ LinearMap.range (quadraticPairProductMap q) := by
      rw [hrangeEq]
      exact hf
    obtain ⟨c, hc⟩ := hfRange
    refine ⟨formMul (a 0) (c 0) + formMul (a 1) (c 1), ?_⟩
    rw [← hc]
    apply Subtype.ext
    simp only [quadraticPairProductMap_apply, hqa]
    simp [formMul]
    ring
  · have hmapInj : Function.Injective (quadraticPairProductMap q) := by
      intro a b hab
      apply quadraticPair_linearRelationMap_injective hqLI hpair
      simpa only [quadraticPairProductMap_apply] using hab
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (quadraticPairProductMap q)) = 6 := by
      rw [LinearMap.finrank_range_of_inj hmapInj,
        Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    have hdimLe := Submodule.finrank_mono hrangeLe
    rw [hrangeDim, hL] at hdimLe
    omega

end TernarySextic
