import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationLinear
import TernarySextic.TernarySexticProof.QuadraticPairCofactors
import TernarySextic.TernarySexticProof.RealResidue
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Coordinate-free obstruction theory for evaluating a linear-syzygy
kernel.  The intended specialization takes `T` to the degree-four factor
product map and `E` to evaluation of its five linear coefficients at a
maximal residue point.

Two lifts with the same evaluation differ by `ker E`; consequently their
`T`-values differ by `T (ker E)`.  The map below is precisely this
well-defined obstruction.  Its kernel is not merely bounded by, but equal
to, the evaluated syzygy image.  Thus failure of full interpolation is
isolated in one explicit quotient map, ready for the `(4,4)` cofactor
calculation. -/

section KernelEvaluationObstruction

variable {K X Y D : Type*}
variable [Field K]
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]
variable [AddCommGroup D] [Module K D]

/-- The obstruction to changing a lift of an evaluated coefficient vector
into an element of `ker T`.  Its target quotients out exactly the changes in
`T` produced by elements invisible to `E`. -/
def kernelEvaluationObstruction
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    (X ⧸ LinearMap.ker E) →ₗ[K]
      (Y ⧸ (LinearMap.ker E).map T) :=
  (LinearMap.ker E).liftQ
    (((LinearMap.ker E).map T).mkQ.comp T) (by
      intro x hx
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩)

@[simp] theorem kernelEvaluationObstruction_mkQ
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) (x : X) :
    kernelEvaluationObstruction T E ((LinearMap.ker E).mkQ x) =
      ((LinearMap.ker E).map T).mkQ (T x) := rfl

/-- Exact image formula in the quotient by equal-evaluation vectors: the
image of the genuine syzygy kernel is exactly the kernel of the lifting
obstruction. -/
theorem map_ker_mkQ_eq_ker_kernelEvaluationObstruction
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    (LinearMap.ker T).map (LinearMap.ker E).mkQ =
      LinearMap.ker (kernelEvaluationObstruction T E) := by
  apply le_antisymm
  · rintro d ⟨x, hxT, rfl⟩
    rw [LinearMap.mem_ker,
      kernelEvaluationObstruction_mkQ]
    have hxTzero : T x = 0 := LinearMap.mem_ker.mp hxT
    rw [hxTzero, map_zero]
  · intro d hd
    obtain ⟨x, rfl⟩ :=
      Submodule.mkQ_surjective (LinearMap.ker E) d
    rw [LinearMap.mem_ker,
      kernelEvaluationObstruction_mkQ] at hd
    have hTx : T x ∈ (LinearMap.ker E).map T :=
      (Submodule.Quotient.mk_eq_zero _).mp hd
    obtain ⟨z, hzE, hzT⟩ := hTx
    refine ⟨x - z, ?_, ?_⟩
    · change T (x - z) = 0
      rw [map_sub, hzT, sub_self]
    · rw [map_sub]
      have hzQ : (LinearMap.ker E).mkQ z = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hzE
      rw [hzQ, sub_zero]

/-- The same obstruction transported through the first isomorphism theorem
to the actual range of the evaluation map. -/
def rangeKernelEvaluationObstruction
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    LinearMap.range E →ₗ[K]
      (Y ⧸ (LinearMap.ker E).map T) :=
  (kernelEvaluationObstruction T E).comp
    E.quotKerEquivRange.symm.toLinearMap

/-- The evaluated image of the true kernel, regarded inside the evaluation
range rather than the ambient codomain. -/
def evaluatedKernelRange
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    Submodule K (LinearMap.range E) :=
  (LinearMap.ker T).map E.rangeRestrict

/-- Coordinate-free evaluated-kernel identity.  This is the form used in
the local `(4,4)` calculation: the only missing evaluated syzygies are
measured by the explicit quotient obstruction. -/
theorem evaluatedKernelRange_eq_ker_rangeKernelEvaluationObstruction
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    evaluatedKernelRange T E =
      LinearMap.ker (rangeKernelEvaluationObstruction T E) := by
  apply le_antisymm
  · rintro d ⟨x, hxT, rfl⟩
    rw [LinearMap.mem_ker]
    change kernelEvaluationObstruction T E
      (E.quotKerEquivRange.symm (E.rangeRestrict x)) = 0
    have hsymm :
        E.quotKerEquivRange.symm (E.rangeRestrict x) =
          (LinearMap.ker E).mkQ x := by
      exact E.quotKerEquivRange_symm_apply_image x
        (LinearMap.mem_range_self E x)
    rw [hsymm]
    rw [kernelEvaluationObstruction_mkQ]
    have hxTzero : T x = 0 := LinearMap.mem_ker.mp hxT
    rw [hxTzero, map_zero]
  · intro d hd
    obtain ⟨x, hx⟩ := d.2
    have hdEq : E.rangeRestrict x = d := by
      apply Subtype.ext
      exact hx
    rw [← hdEq, LinearMap.mem_ker] at hd
    change kernelEvaluationObstruction T E
      (E.quotKerEquivRange.symm (E.rangeRestrict x)) = 0 at hd
    have hsymm :
        E.quotKerEquivRange.symm (E.rangeRestrict x) =
          (LinearMap.ker E).mkQ x := by
      exact E.quotKerEquivRange_symm_apply_image x
        (LinearMap.mem_range_self E x)
    rw [hsymm, kernelEvaluationObstruction_mkQ] at hd
    have hTx : T x ∈ (LinearMap.ker E).map T :=
      (Submodule.Quotient.mk_eq_zero _).mp hd
    obtain ⟨z, hzE, hzT⟩ := hTx
    refine ⟨x - z, ?_, ?_⟩
    · change T (x - z) = 0
      rw [map_sub, hzT, sub_self]
    · apply Subtype.ext
      change E (x - z) = d.1
      rw [map_sub, LinearMap.mem_ker.mp hzE, sub_zero]
      exact hx

/-- Full evaluated-kernel interpolation occurs exactly when the obstruction
vanishes. -/
theorem evaluatedKernelRange_eq_top_iff
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    evaluatedKernelRange T E = ⊤ ↔
      rangeKernelEvaluationObstruction T E = 0 := by
  rw [evaluatedKernelRange_eq_ker_rangeKernelEvaluationObstruction,
    LinearMap.ker_eq_top]

/-- Every evaluated-kernel problem therefore has a sharp dichotomy: either
all candidate evaluations lift to genuine syzygies, or the displayed
obstruction is genuinely nonzero.  In the quadratic-pair specialization,
duality identifies the second alternative with collinearity of the two
restricted cofactor-normal rows and one scalar compatibility equation. -/
theorem evaluatedKernelRange_full_or_exceptional
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D) :
    evaluatedKernelRange T E = ⊤ ∨
      rangeKernelEvaluationObstruction T E ≠ 0 := by
  by_cases hobs : rangeKernelEvaluationObstruction T E = 0
  · exact Or.inl ((evaluatedKernelRange_eq_top_iff T E).2 hobs)
  · exact Or.inr hobs

end KernelEvaluationObstruction

/-! The intrinsic exceptional condition for the two cofactor-normal rows. -/

section RestrictedCofactorCollinearity

variable {K V : Type*} [Field K]
variable [AddCommGroup V] [Module K V]

/-- Two functionals become collinear after restriction to a subspace.  The
coefficients are required not to vanish simultaneously, so this includes
the cases where one restricted row is zero. -/
def RestrictedFunctionalsCollinear
    (M : Submodule K V) (alpha beta : V →ₗ[K] K) : Prop :=
  ∃ r s : K, (r ≠ 0 ∨ s ≠ 0) ∧
    r • alpha.domRestrict M + s • beta.domRestrict M = 0

/-- Collinearity is precisely linear dependence of the two restricted
functionals. -/
theorem restrictedFunctionalsCollinear_iff_not_linearIndependent
    (M : Submodule K V) (alpha beta : V →ₗ[K] K) :
    RestrictedFunctionalsCollinear M alpha beta ↔
      ¬ LinearIndependent K (![alpha.domRestrict M,
        beta.domRestrict M] : Fin 2 → (M →ₗ[K] K)) := by
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨r, s, hrs, hrel⟩
    let c : Fin 2 → K := ![r, s]
    refine ⟨c, ?_, ?_⟩
    · simpa [c, Fin.sum_univ_two] using hrel
    · rcases hrs with hr | hs
      · exact ⟨0, by simpa [c] using hr⟩
      · exact ⟨1, by simpa [c] using hs⟩
  · rintro ⟨c, hrel, ⟨i, hi⟩⟩
    refine ⟨c 0, c 1, ?_, ?_⟩
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · simpa [Fin.sum_univ_two] using hrel

/-- The symmetry mechanism behind the exceptional `(4,4)` fiber.  If a
nonzero functional `gamma` simultaneously factors the restrictions of two
symmetric dual obstruction forms through `alpha` and `beta`, then the two
normal rows become collinear on `M`.

In the cofactor calculation, an extra functional annihilating the
correction range supplies `P`, `Q`, and `gamma`; symmetry of multiplication
supplies `hP` and `hQ`. -/
theorem restrictedFunctionalsCollinear_of_symmetric_common_factor
    (M : Submodule K V) (alpha beta : V →ₗ[K] K)
    (gamma : M →ₗ[K] K)
    (P Q : LinearMap.BilinForm K V)
    (hgamma : gamma ≠ 0)
    (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hPfactor : ∀ (v : V) (m : M),
      P v m = alpha v * gamma m)
    (hQfactor : ∀ (v : V) (m : M),
      Q v m = beta v * gamma m) :
    RestrictedFunctionalsCollinear M alpha beta := by
  have hexGamma : ∃ n : M, gamma n ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hgamma
    ext n
    exact hall n
  obtain ⟨n, hn⟩ := hexGamma
  have hAlphaCross (m : M) :
      alpha m * gamma n = alpha n * gamma m := by
    calc
      alpha m * gamma n = P m n := (hPfactor m n).symm
      _ = P n m := hP.eq m n
      _ = alpha n * gamma m := hPfactor n m
  have hBetaCross (m : M) :
      beta m * gamma n = beta n * gamma m := by
    calc
      beta m * gamma n = Q m n := (hQfactor m n).symm
      _ = Q n m := hQ.eq m n
      _ = beta n * gamma m := hQfactor n m
  have hrelation :
      beta n • alpha.domRestrict M +
        (-alpha n) • beta.domRestrict M = 0 := by
    ext m
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.domRestrict_apply, LinearMap.zero_apply]
    have hmul : gamma n *
        (beta n * alpha m + -alpha n * beta m) = 0 := by
      calc
        gamma n * (beta n * alpha m + -alpha n * beta m) =
            beta n * (alpha m * gamma n) -
              alpha n * (beta m * gamma n) := by ring
        _ = beta n * (alpha n * gamma m) -
              alpha n * (beta n * gamma m) := by
                rw [hAlphaCross m, hBetaCross m]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left hn
  by_cases hcoeff : beta n ≠ 0 ∨ -alpha n ≠ 0
  · exact ⟨beta n, -alpha n, hcoeff, hrelation⟩
  · push Not at hcoeff
    have hAlphaN : alpha n = 0 := neg_eq_zero.mp hcoeff.2
    have hAlphaZero : alpha.domRestrict M = 0 := by
      ext m
      have hprod : alpha m * gamma n = 0 := by
        rw [hAlphaCross m, hAlphaN, zero_mul]
      exact (mul_eq_zero.mp hprod).resolve_right hn
    refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [hAlphaZero]

end RestrictedCofactorCollinearity

end TernarySextic
