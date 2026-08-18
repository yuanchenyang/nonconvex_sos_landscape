import Mathlib.Tactic.Linarith
import TernarySextic.TernarySexticProof.Socp

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- An admissible polynomial in the image of `Aᵤ`. -/
def InAdmissibleImage (u : RankFiveVec) (q : Poly) : Prop :=
  ∃ v : RankFiveVec, IsAdmissibleDirection v ∧ A u v = q

/-- An admissible direction in the kernel of `Aᵤ`. -/
def InAdmissibleKer (u w : RankFiveVec) : Prop :=
  IsAdmissibleDirection w ∧ A u w = 0

/-- Orthogonality of a residual to the admissible image. -/
def ImageOrthogonalResidual
    (B : DotForm) (p : Poly) (u uImg : RankFiveVec) : Prop :=
  ∀ q : Poly, InAdmissibleImage uImg q → B q (residual p u) = 0

/-- Scale one cubic by a constant coefficient relation. -/
def relationDirection (c : Fin 5 → ℝ) (q : Poly) : RankFiveVec :=
  fun i ↦ c i • q

/-- The polynomial represented by a scalar relation among the factors. -/
def relationPoly (u : RankFiveVec) (c : Fin 5 → ℝ) : Poly :=
  ∑ i : Fin 5, c i • u i

theorem relationPoly_add (u : RankFiveVec) (c d : Fin 5 → ℝ) :
    relationPoly u (c + d) = relationPoly u c + relationPoly u d := by
  simp [relationPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem relationPoly_smul (u : RankFiveVec) (a : ℝ) (c : Fin 5 → ℝ) :
    relationPoly u (a • c) = a • relationPoly u c := by
  simp [relationPoly, Pi.smul_apply, smul_smul, Finset.smul_sum]

/-- Linear map whose kernel is the constant relation space. -/
def relationPolyLin (u : RankFiveVec) : (Fin 5 → ℝ) →ₗ[ℝ] Poly where
  toFun := relationPoly u
  map_add' := relationPoly_add u
  map_smul' := relationPoly_smul u

theorem isCubic_relationPoly {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (c : Fin 5 → ℝ) :
    IsCubic (relationPoly u c) := by
  unfold relationPoly IsCubic
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro i _hi
  exact (MvPolynomial.totalDegree_smul_le (c i) (u i)).trans (hu i)

section Elementary

variable {B : DotForm}

theorem isAdmissibleDirection_zero :
    IsAdmissibleDirection (0 : RankFiveVec) := by
  intro i
  simp [IsCubic]

theorem isAdmissibleDirection_add {v w : RankFiveVec}
    (hv : IsAdmissibleDirection v) (hw : IsAdmissibleDirection w) :
    IsAdmissibleDirection (v + w) := by
  intro i
  exact (MvPolynomial.totalDegree_add _ _).trans <| max_le (hv i) (hw i)

theorem isAdmissibleDirection_smul (t : ℝ) {v : RankFiveVec}
    (hv : IsAdmissibleDirection v) :
    IsAdmissibleDirection (t • v) := by
  intro i
  exact (MvPolynomial.totalDegree_smul_le t (v i)).trans (hv i)

theorem A_smul_right (u v : RankFiveVec) (t : ℝ) :
    A u (t • v) = t • A u v := by
  calc
    A u (t • v) = ∑ i : Fin 5, t • (u i * v i) := by
      unfold A
      refine Finset.sum_congr rfl ?_
      intro i _hi
      change u i * (t • v i) = t • (u i * v i)
      exact mul_smul_comm t (u i) (v i)
    _ = t • ∑ i : Fin 5, u i * v i := by
      rw [← Finset.smul_sum]
    _ = t • A u v := by
      simp [A]

theorem relationDirection_admissible (c : Fin 5 → ℝ) {q : Poly}
    (hq : IsCubic q) :
    IsAdmissibleDirection (relationDirection c q) := by
  intro i
  exact (MvPolynomial.totalDegree_smul_le (c i) q).trans hq

theorem A_relationDirection
    (u : RankFiveVec) (c : Fin 5 → ℝ) (q : Poly) :
    A u (relationDirection c q) = relationPoly u c * q := by
  calc
    A u (relationDirection c q) = ∑ i : Fin 5, (c i • u i) * q := by
      simp [A, relationDirection, mul_comm]
    _ = relationPoly u c * q := by
      rw [relationPoly, Finset.sum_mul]

theorem A_relationDirection_eq_zero
    (u : RankFiveVec) (c : Fin 5 → ℝ) (q : Poly)
    (hrel : relationPoly u c = 0) :
    A u (relationDirection c q) = 0 := by
  rw [A_relationDirection, hrel]
  simp

theorem sigma_relationDirection (c : Fin 5 → ℝ) (q : Poly) :
    sigma (relationDirection c q) =
      (∑ i : Fin 5, (c i) ^ 2) • (q ^ 2) := by
  calc
    sigma (relationDirection c q) =
        ∑ i : Fin 5, c i • c i • (q ^ 2) := by
      simp [sigma, relationDirection, pow_two]
    _ = ∑ i : Fin 5, ((c i) ^ 2) • (q ^ 2) := by
      simp [pow_two, smul_smul]
    _ = (∑ i : Fin 5, (c i) ^ 2) • (q ^ 2) := by
      rw [Finset.sum_smul]

theorem sum_sq_pos_of_ne_zero (c : Fin 5 → ℝ) (hc : c ≠ 0) :
    0 < ∑ i : Fin 5, (c i) ^ 2 := by
  have hsnonneg : 0 ≤ ∑ i : Fin 5, (c i) ^ 2 := by
    exact Finset.sum_nonneg fun i _hi ↦ sq_nonneg (c i)
  have hsne : (∑ i : Fin 5, (c i) ^ 2) ≠ 0 := by
    intro hs
    apply hc
    funext i
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (c j))).mp hs i (by simp)
    exact sq_eq_zero_iff.mp hzero
  exact lt_of_le_of_ne hsnonneg (by simpa using hsne.symm)

end Elementary

theorem false_of_negative_curvature_direction
    {B : DotForm} {p : Poly} {u v : RankFiveVec}
    (hsocp : IsSOCP B p u)
    (hvadm : IsAdmissibleDirection v)
    (hA : A u v = 0)
    (hneg : B (sigma v) (residual p u) < 0) :
    False := by
  have hhess : 0 ≤ hessianTerm B p u v := hsocp.2 v hvadm
  have hAterm : B (A u v) (A u v) = 0 := by
    rw [hA]
    simp
  have hsigma_nonneg : 0 ≤ B (sigma v) (residual p u) := by
    simpa [hessianTerm, hAterm] using hhess
  linarith

section Positivity

variable {B : DotForm} [Fact B.toQuadraticMap.PosDef]

/-- A nontrivial constant relation makes every target SOS summand available
as a kernel direction, so a second-order critical point has zero residual. -/
theorem residual_eq_zero_of_constant_relation
    {p : Poly} {u : RankFiveVec} {c : Fin 5 → ℝ}
    (hu : IsAdmissiblePoint u)
    (hrel : relationPoly u c = 0)
    (hc : c ≠ 0)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u) :
    residual p u = 0 := by
  let r := residual p u
  rcases hp with ⟨_, k, qs, hqdeg, hpq⟩
  let s : ℝ := ∑ i : Fin 5, (c i) ^ 2
  have hspos : 0 < s := sum_sq_pos_of_ne_zero c hc
  have hsum_ge : 0 ≤ ∑ i : Fin k, B ((qs i) ^ 2) r := by
    refine Finset.sum_nonneg ?_
    intro i _hi
    let w : RankFiveVec := relationDirection c (qs i)
    have hwadm : IsAdmissibleDirection w :=
      relationDirection_admissible c (hqdeg i)
    have hwA : A u w = 0 :=
      A_relationDirection_eq_zero u c (qs i) hrel
    have hhess : 0 ≤ hessianTerm B p u w := hsocp.2 w hwadm
    have hsqi : 0 ≤ s * B ((qs i) ^ 2) r := by
      simpa [w, s, r, hessianTerm, hwA, sigma_relationDirection] using hhess
    have : 0 ≤ B ((qs i) ^ 2) (residual p u) := by
      nlinarith
    exact this
  have hp_ge : 0 ≤ B p r := by
    rw [hpq]
    simpa [r] using hsum_ge
  have hsigma_zero : B (sigma u) r = 0 :=
    focp_sigma_residual_eq_zero (B := B) hsocp.1 hu
  have hobj_formula : objective B p u = -(B p r) := by
    subst r
    have hsigma_zero' : B (sigma u) (sigma u - p) = 0 := by
      simpa [residual] using hsigma_zero
    calc
      objective B p u = B (sigma u - p) (sigma u - p) := by
        simp [objective, residual]
      _ = B (sigma u) (sigma u - p) - B p (sigma u - p) := by
        simp only [sub_eq_add_neg, dot_add_left, dot_neg_left]
      _ = -B p (sigma u - p) := by
        rw [hsigma_zero', zero_sub]
      _ = -(B p (residual p u)) := by
        simp [residual]
  have hle : objective B p u ≤ 0 := by
    rw [hobj_formula]
    linarith
  have hge : 0 ≤ objective B p u := objective_nonneg (B := B) p u
  have hobj : objective B p u = 0 := by
    linarith
  exact (objective_eq_zero_iff_residual_eq_zero (B := B)).mp hobj

theorem residual_eq_zero_of_relationPolyLin_ker_ne_bot
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (hrelker : LinearMap.ker (relationPolyLin u) ≠ ⊥) :
    residual p u = 0 := by
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hrelker with
    ⟨c, hc, hcne⟩
  have hrel : relationPoly u c = 0 := by
    simpa [relationPolyLin] using hc
  exact residual_eq_zero_of_constant_relation
    (B := B) (u := u) hu hrel hcne hp hsocp

theorem residual_eq_zero_or_relationPolyLin_ker_eq_bot
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u) :
    residual p u = 0 ∨ LinearMap.ker (relationPolyLin u) = ⊥ := by
  by_cases hrelker : LinearMap.ker (relationPolyLin u) = ⊥
  · exact Or.inr hrelker
  · exact Or.inl
      (residual_eq_zero_of_relationPolyLin_ker_ne_bot
        (B := B) hu hp hsocp hrelker)

end Positivity

end TernarySextic
