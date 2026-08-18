import TernarySextic.TernarySexticProof.Syzygy

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The common-factor branch, stated with degree tags so that the factor is a
genuine nonzero projective linear form (not merely an arbitrary affine
polynomial divisor). -/

/-- All five cubics have the same nonzero tagged linear factor.  Cofactors are
stored explicitly, which prevents degree information from being lost through
affine-chart coercions. -/
def FactorCubicsHaveCommonLinearFactor (u : RankFiveVec) : Prop :=
  ∃ (ell : Form 1) (h : Fin 5 → Form 2),
    ell.1 ≠ 0 ∧ ∀ i, u i = (formMul ell (h i)).1

theorem FactorCubicsHaveCommonLinearFactor.admissible
    {u : RankFiveVec} (hu : FactorCubicsHaveCommonLinearFactor u) :
    IsAdmissiblePoint u := by
  rcases hu with ⟨ell, h, _hell, hu⟩
  intro i
  rw [hu i]
  exact (formMul ell (h i)).2

theorem FactorCubicsHaveCommonLinearFactor.factor_ne_zero
    {u : RankFiveVec} (hu : FactorCubicsHaveCommonLinearFactor u) :
    ∃ ell : Form 1, ell.1 ≠ 0 ∧
      ∃ h : Fin 5 → Form 2, ∀ i, u i = (formMul ell (h i)).1 := by
  rcases hu with ⟨ell, h, hell, hu⟩
  exact ⟨ell, hell, h, hu⟩

/-- Consumer-facing statement of the entire common-linear-factor branch. -/
def HasCommonFactorResolutionTheorem : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    FactorCubicsHaveCommonLinearFactor u →
    residual p u = 0

/-- Span of a chosen five-tuple of quadratic cofactors. -/
def cofactorSpan (h : Fin 5 → Form 2) : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range h)

/-- The constant-coefficient presentation of the coordinate span. -/
def relationPolySpanLin (u : RankFiveVec) :
    (Fin 5 → ℝ) →ₗ[ℝ] spanU u where
  toFun c := ⟨relationPoly u c, by
    refine Submodule.sum_mem _ (fun i _hi ↦ ?_)
    exact Submodule.smul_mem _ (c i)
      (Submodule.subset_span ⟨i, rfl⟩)⟩
  map_add' := by
    intro c d
    apply Subtype.ext
    exact relationPoly_add u c d
  map_smul' := by
    intro a c
    apply Subtype.ext
    exact relationPoly_smul u a c

@[simp] theorem relationPolySpanLin_val
    (u : RankFiveVec) (c : Fin 5 → ℝ) :
    (relationPolySpanLin u c).1 = relationPoly u c := rfl

theorem relationPolySpanLin_bijective
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) :
    Function.Bijective (relationPolySpanLin u) := by
  constructor
  · intro c d hcd
    apply funext
    intro i
    apply sub_eq_zero.mp
    have hsum : ∑ j : Fin 5, (c - d) j • u j = 0 := by
      have hval := congrArg Subtype.val hcd
      have hsumEq : ∑ j : Fin 5, c j • u j =
          ∑ j : Fin 5, d j • u j := by
        simpa [relationPolySpanLin, relationPoly] using hval
      simpa [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] using
        (sub_eq_zero.mpr hsumEq)
    exact Fintype.linearIndependent_iff.mp hu (c - d) hsum i
  · intro x
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp x.2 with
      ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact hc

/-- For independent factors, coefficient vectors and the coordinate span are
canonically linearly equivalent. -/
def factorCoefficientEquiv
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) :
    (Fin 5 → ℝ) ≃ₗ[ℝ] spanU u :=
  LinearEquiv.ofBijective (relationPolySpanLin u)
    (relationPolySpanLin_bijective hu)

@[simp] theorem factorCoefficientEquiv_apply_val
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) (c : Fin 5 → ℝ) :
    (factorCoefficientEquiv hu c).1 = relationPoly u c := rfl

theorem relationPoly_factorCoefficientEquiv_symm
    {u : RankFiveVec} (hu : LinearIndependent ℝ u) (s : spanU u) :
    relationPoly u ((factorCoefficientEquiv hu).symm s) = s.1 := by
  have h := (factorCoefficientEquiv hu).apply_symm_apply s
  exact congrArg Subtype.val h

theorem cofactor_linearIndependent
    {u : RankFiveVec} {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (huLI : LinearIndependent ℝ u) :
    LinearIndependent ℝ h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcval : ∑ j : Fin 5, c j • (h j).1 = 0 := by
    have hval := congrArg Subtype.val hc
    simpa using hval
  have hsum : ∑ j : Fin 5, c j • u j = 0 := by
    calc
      ∑ j : Fin 5, c j • u j =
          ∑ j : Fin 5, c j • (formMul ell (h j)).1 := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        rw [hu j]
      _ = ell.1 * ∑ j : Fin 5, c j • (h j).1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _hj
        simp [formMul, MvPolynomial.smul_eq_C_mul]
        ring
      _ = 0 := by rw [hcval, mul_zero]
  exact Fintype.linearIndependent_iff.mp huLI c hsum i

theorem finrank_cofactorSpan_eq_five
    {h : Fin 5 → Form 2} (hli : LinearIndependent ℝ h) :
    Module.finrank ℝ (cofactorSpan h) = 5 := by
  calc
    Module.finrank ℝ (cofactorSpan h) = Fintype.card (Fin 5) :=
      finrank_span_eq_card hli
    _ = 5 := by simp

/-- Contraction of a sextic functional by a tagged linear form, viewed as a
`(2,3)` catalecticant. -/
def commonFactorContractionPairing
    (lambda : ApolarFunctional) (ell : Form 1) :
    Form 2 →ₗ[ℝ] Module.Dual ℝ (Form 3) :=
  (apolarPairingAt lambda 3 3).comp (formMulLeft ell)

@[simp] theorem commonFactorContractionPairing_apply
    (lambda : ApolarFunctional) (ell : Form 1) (a : Form 2) (q : Form 3) :
    commonFactorContractionPairing lambda ell a q =
      lambda (ell.1 * a.1 * q.1) := by
  rfl

theorem cofactorSpan_le_ker_commonFactorContractionPairing
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (hfocp : IsFOCP B p u) :
    cofactorSpan h ≤ LinearMap.ker
      (commonFactorContractionPairing (residualFunctional B p u) ell) := by
  refine Submodule.span_le.mpr ?_
  rintro a ⟨i, rfl⟩
  change commonFactorContractionPairing
      (residualFunctional B p u) ell (h i) = 0
  ext q
  have hdir : IsAdmissibleDirection (Pi.single i q.1 : RankFiveVec) :=
    singleDirection_admissible i q.2
  have hzero := hfocp (Pi.single i q.1) hdir
  simpa [commonFactorContractionPairing_apply, A_singleDirection, hu i,
    formMul, mul_assoc] using hzero

theorem commonFactorContractionPairing_rank_le_one
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (huLI : LinearIndependent ℝ u)
    (hfocp : IsFOCP B p u) :
    Module.finrank ℝ (LinearMap.range
      (commonFactorContractionPairing (residualFunctional B p u) ell)) ≤ 1 := by
  have hhLI : LinearIndependent ℝ h := cofactor_linearIndependent hu huLI
  have hspan := finrank_cofactorSpan_eq_five hhLI
  have hle := cofactorSpan_le_ker_commonFactorContractionPairing hu hfocp
  have hker : 5 ≤ Module.finrank ℝ (LinearMap.ker
      (commonFactorContractionPairing (residualFunctional B p u) ell)) := by
    rw [← hspan]
    exact Submodule.finrank_mono hle
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (commonFactorContractionPairing (residualFunctional B p u) ell)
  have hdim : Module.finrank ℝ (Form 2) = 6 := finrank_form_two
  omega

theorem commonFactorContractionPairing_eq_zero_or_rank_one
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1} {h : Fin 5 → Form 2}
    (hu : ∀ i, u i = (formMul ell (h i)).1)
    (huLI : LinearIndependent ℝ u)
    (hfocp : IsFOCP B p u) :
    commonFactorContractionPairing (residualFunctional B p u) ell = 0 ∨
      Module.finrank ℝ (LinearMap.range
        (commonFactorContractionPairing (residualFunctional B p u) ell)) = 1 := by
  have hle := commonFactorContractionPairing_rank_le_one hu huLI hfocp
  by_cases hz : commonFactorContractionPairing
      (residualFunctional B p u) ell = 0
  · exact Or.inl hz
  · right
    have hpos : 0 < Module.finrank ℝ (LinearMap.range
        (commonFactorContractionPairing (residualFunctional B p u) ell)) := by
      rw [Nat.pos_iff_ne_zero]
      intro hrange
      have hrangeBot : LinearMap.range
          (commonFactorContractionPairing (residualFunctional B p u) ell) = ⊥ :=
        Submodule.finrank_eq_zero.mp hrange
      apply hz
      apply LinearMap.range_eq_bot.mp
      exact hrangeBot
    omega

/-- The exact finite product identity used in the zero-contraction branch.
The geometric dimension argument only has to supply `a`, `h`, and `b`; this
lemma performs the certificate assembly with all degree tags visible. -/
theorem hasSyzygyCertificate_of_commonFactor_expansion
    {iota : Type} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell a : Form 1} {h b : iota → Form 2} {q : Poly}
    (hell : ell.1 ≠ 0)
    (ha : a.1 ≠ 0)
    (hmL : ∀ j, (formMul ell (h j)).1 ∈ spanU u)
    (hnK : ∀ j, (formMul ell (b j)).1 ∈ catalecticantKernel B p u)
    (hsL : (formMul ell (formMul ell a)).1 ∈ spanU u)
    (hexp : (∑ j : iota, (formMul (h j) (b j)).1) = a.1 * q) :
    HasSyzygyCertificate B p u q := by
  classical
  let m : iota → Poly := fun j ↦ (formMul ell (h j)).1
  let n : iota → Poly := fun j ↦ (formMul ell (b j)).1
  let s : Poly := (formMul ell (formMul ell a)).1
  have hsne : s ≠ 0 := by
    dsimp [s, formMul]
    exact mul_ne_zero hell (mul_ne_zero hell ha)
  refine hasSyzygyCertificate_of_product_identity
    (B := B) (p := p) (u := u) (m := m) (n := n) (s := s)
      (fun j ↦ by simpa [m] using hmL j)
      (fun j ↦ by simpa [n] using hnK j)
      (by simpa [s] using hsL) hsne ?_
  calc
    (∑ j : iota, m j * n j) =
        ell.1 ^ 2 * ∑ j : iota, (h j).1 * (b j).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _hj
      simp [m, n, formMul]
      ring
    _ = ell.1 ^ 2 * (a.1 * q) := by
      congr 1
    _ = s * q := by
      simp [s, formMul]
      ring

end TernarySextic
