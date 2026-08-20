import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationEvaluatedBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The explicit nonreal exceptional chart in the coprime `(4,4)` row
calculation.

Let `n` be the real line vanishing at a nonreal residue and choose real
linear forms `x,y` with values `theta,1`.  In the independent-normal chart
the cofactor hyperplane has the basis

`(n,0), (y,0), (0,n), (0,x), (x,-y)`.

Modulo the quadrics divisible by `n`, write the two quadrics as `r₀ g` and
`r₁ g`, where

`g = x² - Axy - By²`.

Two row-zero Koszul syzygies give two residue directions.  The displayed
row--Koszul syzygy below gives a third direction with isolated coordinate
`(A r₀ + r₁) - r₀ theta`.  A genuinely nonreal `theta` makes that
coordinate nonzero unless `r₀=r₁=0`.  Thus rank two forces both
quadrics to be divisible by `n`, exactly the forbidden common factor. -/

section ExceptionalChart

/-- Normalized basis of the independent-normal cofactor hyperplane. -/
def exceptionalChartCofactors (n x y : Form 1) :
    Fin 5 → Fin 2 → Form 1 :=
  ![![n, 0], ![y, 0], ![0, n], ![0, x], ![x, -y]]

/-- The five normalized cofactor columns form a basis of their
hyperplane whenever `n,x,y` are independent. -/
theorem exceptionalChartCofactors_linearIndependent
    (n x y : Form 1)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    LinearIndependent ℝ (exceptionalChartCofactors n x y) := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc i
  have hleft := congrFun hc (0 : Fin 2)
  have hleft' :
      ∑ k : Fin 3, (![c 0, c 4, c 1] k) • (![n, x, y] k) = 0 := by
    simpa [exceptionalChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using hleft
  have hc0 : c 0 = 0 := hlin (![c 0, c 4, c 1]) hleft' 0
  have hc4 : c 4 = 0 := hlin (![c 0, c 4, c 1]) hleft' 1
  have hc1 : c 1 = 0 := hlin (![c 0, c 4, c 1]) hleft' 2
  have hright := congrFun hc (1 : Fin 2)
  have hright' :
      ∑ k : Fin 3, (![c 2, c 3, -c 4] k) • (![n, x, y] k) = 0 := by
    simpa [exceptionalChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_three] using hright
  have hc2 : c 2 = 0 := hlin (![c 2, c 3, -c 4]) hright' 0
  have hc3 : c 3 = 0 := hlin (![c 2, c 3, -c 4]) hright' 1
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4

/-- The binary quadratic relation attached to
`theta² = A theta + B`. -/
def exceptionalChartBinaryQuadric
    (A B : ℝ) (x y : Form 1) : Form 2 :=
  formMul x x - A • formMul x y - B • formMul y y

/-- First row-zero syzygy in the exceptional chart. -/
def exceptionalChartLeftSyzygy (n y : Form 1) : Fin 5 → Form 1 :=
  ![-y, n, 0, 0, 0]

/-- Second row-zero syzygy in the exceptional chart. -/
def exceptionalChartRightSyzygy (n x : Form 1) : Fin 5 → Form 1 :=
  ![0, 0, -x, n, 0]

/-- A third row-zero syzygy.  Away from the exceptional fiber where the
common normal-kernel coordinate `n` evaluates to zero, this already gives
the third residue direction. -/
def exceptionalChartBridgeSyzygy
    (n x y : Form 1) : Fin 5 → Form 1 :=
  ![-x, 0, y, 0, n]

/-- The row--Koszul syzygy which detects the transverse coefficients of
the two quadrics. -/
def exceptionalChartTransverseSyzygy
    (A B r₀ r₁ : ℝ) (x y : Form 1) (l₀ l₁ : Form 1) :
    Fin 5 → Form 1 :=
  ![l₁,
    (B * r₀ - A * r₁) • x + (-B * r₁) • y,
    -l₀,
    (-r₀) • x + (A * r₀ + r₁) • y,
    r₁ • x + (-B * r₀) • y]

theorem exceptionalChartLeftSyzygy_rows
    (n x y : Form 1) :
    quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartLeftSyzygy n y) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartLeftSyzygy, Fin.sum_univ_five, formMul]
    ring
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartLeftSyzygy, Fin.sum_univ_five, formMul]

theorem exceptionalChartRightSyzygy_rows
    (n x y : Form 1) :
    quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartRightSyzygy n x) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartRightSyzygy, Fin.sum_univ_five, formMul]
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartRightSyzygy, Fin.sum_univ_five, formMul]
    ring

theorem exceptionalChartBridgeSyzygy_rows
    (n x y : Form 1) :
    quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartBridgeSyzygy n x y) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartBridgeSyzygy, Fin.sum_univ_five, formMul]
    ring
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartBridgeSyzygy, Fin.sum_univ_five, formMul]
    ring

/-- The transverse vector has quadratic rows `(q₁,-q₀)`. -/
theorem exceptionalChartTransverseSyzygy_rows
    (q : Fin 2 → Form 2)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (hq₀ : q 0 = r₀ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₀)
    (hq₁ : q 1 = r₁ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₁) :
    quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁) =
      quadraticPairQuadraticKoszul q := by
  funext j
  fin_cases j
  · change quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁) 0 =
      quadraticPairQuadraticKoszul q 0
    rw [show quadraticPairQuadraticKoszul q 0 = q 1 by
      rfl, hq₁]
    apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartTransverseSyzygy,
      exceptionalChartBinaryQuadric, Fin.sum_univ_five,
      formMul, MvPolynomial.smul_eq_C_mul]
    ring
  · change quadraticCofactorRowMap (exceptionalChartCofactors n x y)
        (exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁) 1 =
      quadraticPairQuadraticKoszul q 1
    rw [show quadraticPairQuadraticKoszul q 1 = -q 0 by
      rfl, hq₀]
    apply Subtype.ext
    simp [quadraticCofactorRowMap, exceptionalChartCofactors,
      exceptionalChartTransverseSyzygy,
      exceptionalChartBinaryQuadric, Fin.sum_univ_five,
      formMul, MvPolynomial.smul_eq_C_mul]
    ring

/-- The isolated transverse evaluation is nonzero unless both real
transverse coefficients vanish. -/
theorem exceptionalChart_transverseEvaluation_ne_zero
    {K : Type*} [Field K] [Algebra ℝ K]
    {theta : K} (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (A r₀ r₁ : ℝ) (hr : r₀ ≠ 0 ∨ r₁ ≠ 0) :
    algebraMap ℝ K (-r₀) * theta +
        algebraMap ℝ K (A * r₀ + r₁) ≠ 0 := by
  intro hzero
  have heq : algebraMap ℝ K r₀ * theta =
      algebraMap ℝ K (A * r₀ + r₁) := by
    rw [map_neg, neg_mul] at hzero
    have hEq := eq_neg_of_add_eq_zero_right hzero
    simpa using hEq.symm
  obtain ⟨hr₀, hrest⟩ :=
    real_mul_nonreal_eq_real_forces_zero htheta heq
  rcases hr with hr₀ne | hr₁ne
  · exact hr₀ne hr₀
  · apply hr₁ne
    simpa [hr₀] using hrest

/-- Scale-invariant form of the transverse nonvanishing calculation.  It
is the version used when `x,y` are chosen from the cofactor normal rather
than normalized by the residue evaluation. -/
theorem exceptionalChart_transverseEvaluation_scaled_ne_zero
    {K : Type*} [Field K] [Algebra ℝ K]
    {theta eta : K} (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (heta : eta ≠ 0)
    (A r₀ r₁ : ℝ) (hr : r₀ ≠ 0 ∨ r₁ ≠ 0) :
    algebraMap ℝ K (-r₀) * (theta * eta) +
        algebraMap ℝ K (A * r₀ + r₁) * eta ≠ 0 := by
  have hdelta : algebraMap ℝ K (-r₀) * theta +
      algebraMap ℝ K (A * r₀ + r₁) ≠ 0 :=
    exceptionalChart_transverseEvaluation_ne_zero htheta A r₀ r₁ hr
  have hfactor :
      algebraMap ℝ K (-r₀) * (theta * eta) +
          algebraMap ℝ K (A * r₀ + r₁) * eta =
        (algebraMap ℝ K (-r₀) * theta +
          algebraMap ℝ K (A * r₀ + r₁)) * eta := by
    ring
  rw [hfactor]
  exact mul_ne_zero hdelta heta

/-- The three explicit residue vectors used in the exceptional chart. -/
def exceptionalChartEvaluationFamily
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1) :
    Fin 3 → (Fin 5 → K) :=
  ![coordinatewiseFormOneEvaluation rho
      (exceptionalChartLeftSyzygy n y),
    coordinatewiseFormOneEvaluation rho
      (exceptionalChartRightSyzygy n x),
    coordinatewiseFormOneEvaluation rho
      (exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁)]

/-- Three row-zero residue vectors in the independent-normal chart. -/
def exceptionalChartRowZeroEvaluationFamily
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (n x y : Form 1) :
    Fin 3 → (Fin 5 → K) :=
  ![coordinatewiseFormOneEvaluation rho
      (exceptionalChartLeftSyzygy n y),
    coordinatewiseFormOneEvaluation rho
      (exceptionalChartRightSyzygy n x),
    coordinatewiseFormOneEvaluation rho
      (exceptionalChartBridgeSyzygy n x y)]

/-- If the common kernel of the two normal rows is visible at the residue,
the three explicit row-zero syzygies are already independent. -/
theorem exceptionalChartRowZeroEvaluationFamily_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (n x y : Form 1)
    (hn : rho n ≠ 0) :
    LinearIndependent K
      (exceptionalChartRowZeroEvaluationFamily rho n x y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc₂ : c 2 = 0 := by
    have hcoord := congrFun hc (4 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartRowZeroEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartBridgeSyzygy,
      coordinatewiseFormOneEvaluation_apply] at hcoord
    exact hcoord.resolve_right hn
  have hc₀ : c 0 = 0 := by
    have hcoord := congrFun hc (1 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartRowZeroEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartBridgeSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂] at hcoord
    exact hcoord.resolve_right hn
  have hc₁ : c 1 = 0 := by
    have hcoord := congrFun hc (3 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartRowZeroEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartBridgeSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂] at hcoord
    exact hcoord.resolve_right hn
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

/-- When at least one transverse coefficient is nonzero, the two row-zero
directions and the transverse row--Koszul direction are independent over
the nonreal residue field. -/
theorem exceptionalChartEvaluationFamily_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (theta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (hn : rho n = 0) (hx : rho x = theta) (hy : rho y = 1)
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0) :
    LinearIndependent K
      (exceptionalChartEvaluationFamily rho A B r₀ r₁ n x y l₀ l₁) := by
  have hdelta : algebraMap ℝ K (-r₀) * theta +
      algebraMap ℝ K (A * r₀ + r₁) ≠ 0 :=
    exceptionalChart_transverseEvaluation_ne_zero htheta A r₀ r₁ hr
  have hthetaZero : theta ≠ 0 := by
    intro hzero
    apply htheta
    refine ⟨0, ?_⟩
    simp [hzero]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc₂ : c 2 = 0 := by
    have hcoord := congrFun hc (3 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, map_add, map_smul,
      hn, hx, hy, Algebra.smul_def] at hcoord
    exact hcoord.resolve_right (by simpa using hdelta)
  have hc₀ : c 0 = 0 := by
    have hcoord := congrFun hc (0 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂, hy] at hcoord
    exact hcoord
  have hc₁ : c 1 = 0 := by
    have hcoord := congrFun hc (2 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂, hx] at hcoord
    exact hcoord.resolve_right hthetaZero
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

/-- Scale-invariant exceptional-chart independence.  Here
`rho x = theta * eta` and `rho y = eta`; no real normalization of the
chosen cofactor-normal basis is required. -/
theorem exceptionalChartEvaluationFamily_scaled_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (theta eta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (heta : eta ≠ 0)
    (hn : rho n = 0) (hx : rho x = theta * eta) (hy : rho y = eta)
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0) :
    LinearIndependent K
      (exceptionalChartEvaluationFamily rho A B r₀ r₁ n x y l₀ l₁) := by
  have hdelta : algebraMap ℝ K (-r₀) * (theta * eta) +
      algebraMap ℝ K (A * r₀ + r₁) * eta ≠ 0 :=
    exceptionalChart_transverseEvaluation_scaled_ne_zero
      htheta heta A r₀ r₁ hr
  have hthetaZero : theta ≠ 0 := by
    intro hzero
    apply htheta
    refine ⟨0, ?_⟩
    simp [hzero]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc₂ : c 2 = 0 := by
    have hcoord := congrFun hc (3 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, map_add, map_smul,
      hn, hx, hy, Algebra.smul_def] at hcoord
    exact hcoord.resolve_right (by simpa using hdelta)
  have hc₀ : c 0 = 0 := by
    have hcoord := congrFun hc (0 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂, hy] at hcoord
    exact hcoord.resolve_right heta
  have hc₁ : c 1 = 0 := by
    have hcoord := congrFun hc (2 : Fin 5)
    simp [Fin.sum_univ_three, exceptionalChartEvaluationFamily,
      exceptionalChartLeftSyzygy, exceptionalChartRightSyzygy,
      exceptionalChartTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, hc₂, hx] at hcoord
    exact hcoord.resolve_right (not_or.mpr ⟨hthetaZero, heta⟩)
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

/-- The standard exceptional-chart row--Koszul residue span has dimension
at least three unless both transverse coefficients vanish. -/
theorem three_le_finrank_exceptionalChartRowSyzygySpan
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (theta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (hn : rho n = 0) (hx : rho x = theta) (hy : rho y = 1)
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0)
    (hq₀ : q 0 = r₀ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₀)
    (hq₁ : q 1 = r₁ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₁) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap (exceptionalChartCofactors n x y)) ↦
        coordinatewiseFormOneEvaluation rho
          (s : Fin 5 → Form 1))) := by
  let W : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun s :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap (exceptionalChartCofactors n x y)) ↦
      coordinatewiseFormOneEvaluation rho (s : Fin 5 → Form 1))
  let v := exceptionalChartEvaluationFamily rho A B r₀ r₁ n x y l₀ l₁
  have hvLI : LinearIndependent K v :=
    exceptionalChartEvaluationFamily_linearIndependent
      rho A B r₀ r₁ n x y l₀ l₁ theta htheta hn hx hy hr
  have hvLe : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · let s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap (exceptionalChartCofactors n x y)) :=
        ⟨exceptionalChartLeftSyzygy n y, by
          rw [Submodule.mem_comap, exceptionalChartLeftSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨s, rfl⟩
    · let s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap (exceptionalChartCofactors n x y)) :=
        ⟨exceptionalChartRightSyzygy n x, by
          rw [Submodule.mem_comap, exceptionalChartRightSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨s, rfl⟩
    · let s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap (exceptionalChartCofactors n x y)) :=
        ⟨exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁, by
          rw [Submodule.mem_comap,
            exceptionalChartTransverseSyzygy_rows q A B r₀ r₁ n x y l₀ l₁
              hq₀ hq₁]
          exact Submodule.mem_span_singleton_self _⟩
      exact ⟨s, rfl⟩
  have hvDim : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hvLI]
    simp
  change 3 ≤ Module.finrank K W
  calc
    3 = Module.finrank K (Submodule.span K (Set.range v)) := hvDim.symm
    _ ≤ Module.finrank K W := Submodule.finrank_mono hvLe

end ExceptionalChart

end TernarySextic
