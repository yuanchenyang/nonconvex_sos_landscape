import TernarySextic.TernarySexticProof.GcdFreeApolar
import TernarySextic.TernarySexticProof.FlatLefschetz44
import TernarySextic.TernarySexticProof.LinearPairQuadraticProducts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

/-! Generator data for the non-complete-intersection flat `(4,4)` branch.

When the two quadratic apolar generators share a linear factor, their
linear multiples fill a five-plane in the six-dimensional cubic apolar
kernel.  One additional cubic generator completes the kernel.  This is the
tagged `(2,2,3)` Hilbert--Burch branch. -/

/-- The linear cofactors of an independent quadratic pair with a common
nonzero factor are themselves independent. -/
theorem linearPairCofactors_linearIndependent_of_factor
    {q : Fin 2 → Form 2} {ell : Form 1} {a : Fin 2 → Form 1}
    (hqLI : LinearIndependent ℝ q)
    (hqa : ∀ i : Fin 2, q i = formMul ell (a i)) :
    LinearIndependent ℝ a := by
  rw [Fintype.linearIndependent_iff] at hqLI ⊢
  intro c hc i
  apply hqLI c ?_ i
  calc
    ∑ j : Fin 2, c j • q j =
        ∑ j : Fin 2, c j • formMul ell (a j) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hqa]
    _ = formMul ell (∑ j : Fin 2, c j • a j) := by
      apply Subtype.ext
      simp [formMul, MvPolynomial.smul_eq_C_mul,
        Fin.sum_univ_two]
      ring
    _ = 0 := by rw [hc]; simp

/-- In the common-factor case, the only degree-one relation of the
quadratic pair is the Koszul relation of its linear cofactors. -/
theorem quadraticPairProductMap_ker_eq_cofactorKoszulLine
    {q : Fin 2 → Form 2} {ell : Form 1} {a : Fin 2 → Form 1}
    (hell : ell ≠ 0) (haLI : LinearIndependent ℝ a)
    (hqa : ∀ i : Fin 2, q i = formMul ell (a i)) :
    LinearMap.ker (quadraticPairProductMap q) =
      ℝ ∙ linearPairKoszul a := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hfactor : formMul ell (linearPairProductMap a v) = 0 := by
      apply Subtype.ext
      have hval := congrArg Subtype.val hv
      change (q 0).1 * (v 0).1 + (q 1).1 * (v 1).1 = 0 at hval
      change ell.1 * ((a 0).1 * (v 0).1 + (a 1).1 * (v 1).1) = 0
      rw [hqa 0, hqa 1] at hval
      calc
        ell.1 * ((a 0).1 * (v 0).1 + (a 1).1 * (v 1).1) =
            ell.1 * (a 0).1 * (v 0).1 + ell.1 * (a 1).1 * (v 1).1 := by
          ring
        _ = 0 := by simpa [formMul] using hval
    have hlinear : linearPairProductMap a v = 0 := by
      apply formMulLeft_injective hell
      change formMul ell (linearPairProductMap a v) = formMul ell 0
      simpa using hfactor
    exact linearPairProductMap_ker_le_koszulLine haLI
      (by rwa [LinearMap.mem_ker])
  · rw [Submodule.span_le]
    intro v hv
    rcases hv with rfl
    change quadraticPairProductMap q (linearPairKoszul a) = 0
    apply Subtype.ext
    simp [quadraticPairProductMap, linearPairKoszul, hqa, formMul]
    ring

/-- The common-factor quadratic pair has a five-dimensional space of
linear multiples. -/
theorem finrank_range_quadraticPairProductMap_of_commonFactor
    {q : Fin 2 → Form 2} {ell : Form 1} {a : Fin 2 → Form 1}
    (hell : ell ≠ 0) (haLI : LinearIndependent ℝ a)
    (hqa : ∀ i : Fin 2, q i = formMul ell (a i)) :
    Module.finrank ℝ (LinearMap.range (quadraticPairProductMap q)) = 5 := by
  have hkoszulNe : linearPairKoszul a ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero (0 : Fin 2)
    exact LinearIndependent.ne_zero (1 : Fin 2) haLI (by
      simpa [linearPairKoszul] using hcoord)
  have hker : Module.finrank ℝ
      (LinearMap.ker (quadraticPairProductMap q)) = 1 := by
    rw [quadraticPairProductMap_ker_eq_cofactorKoszulLine
      hell haLI hqa, finrank_span_singleton hkoszulNe]
  have hrankNullity :=
    (quadraticPairProductMap q).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → Form 1) = 6 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain, hker] at hrankNullity
  omega

/-- A chosen extra cubic completing the common-factor quadratic products
to the full flat cubic apolar kernel. -/
structure Flat44CommonGeneratorData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4) where
  ell : Form 1
  ell_ne_zero : ell ≠ 0
  cofactor : Fin 2 → Form 1
  quadratic_factor : ∀ i : Fin 2,
    degreeTwoApolarQuadrics44 lambda h2 i =
      formMul ell (cofactor i)
  cofactor_linearIndependent : LinearIndependent ℝ cofactor
  cubic : Form 3
  cubic_mem : cubic ∈ leftApolarKernel lambda 3 3
  cubic_not_pairRange : cubic ∉ LinearMap.range
    (quadraticPairProductMap (degreeTwoApolarQuadrics44 lambda h2))
  cubicKernel_eq : leftApolarKernel lambda 3 3 =
    LinearMap.range
      (quadraticPairProductMap (degreeTwoApolarQuadrics44 lambda h2)) ⊔
      ℝ ∙ cubic

/-- Every flat `(4,4)` apolar algebra whose quadratic pair has a common
factor admits the canonical `(2,2,3)` generator data. -/
theorem exists_flat44CommonGeneratorData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (h3 : apolarHilbertValue lambda 3 3 = 4)
    (hcommon : QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 lambda h2)) :
    Nonempty (Flat44CommonGeneratorData lambda h2) := by
  let q := degreeTwoApolarQuadrics44 lambda h2
  obtain ⟨ell, hell, a, hqa⟩ := hcommon
  have hqLI : LinearIndependent ℝ q :=
    degreeTwoApolarQuadrics44_linearIndependent lambda h2
  have haLI : LinearIndependent ℝ a :=
    linearPairCofactors_linearIndependent_of_factor hqLI hqa
  let Q : Submodule ℝ (Form 3) :=
    LinearMap.range (quadraticPairProductMap q)
  let K : Submodule ℝ (Form 3) := leftApolarKernel lambda 3 3
  have hQdim : Module.finrank ℝ Q = 5 := by
    exact finrank_range_quadraticPairProductMap_of_commonFactor
      hell haLI hqa
  have hQleK : Q ≤ K := by
    rintro _ ⟨v, rfl⟩
    exact (leftApolarKernel lambda 3 3).add_mem
      (formMul_mem_leftApolarKernel (q 0) (v 0)
        (degreeTwoApolarQuadrics44_mem lambda h2 0))
      (formMul_mem_leftApolarKernel (q 1) (v 1)
        (degreeTwoApolarQuadrics44_mem lambda h2 1))
  have hKdim : Module.finrank ℝ K = 6 :=
    finrank_leftApolarKernel_three_of_hilbert_eq_four h3
  have hQltK : Q < K := by
    refine lt_of_le_of_ne hQleK ?_
    intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 3) ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ Q = Module.finrank ℝ K at hdim
    rw [hQdim, hKdim] at hdim
    omega
  obtain ⟨f, hfK, hfQ⟩ := SetLike.exists_of_lt hQltK
  have hfne : f ≠ 0 := by
    intro hzero
    apply hfQ
    rw [hzero]
    exact Q.zero_mem
  let F : Submodule ℝ (Form 3) := ℝ ∙ f
  have hdis : Disjoint Q F :=
    Submodule.disjoint_span_singleton_of_notMem hfQ
  have hsupDim : Module.finrank ℝ ↥(Q ⊔ F) = 6 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Q F
    rw [hdis.eq_bot, finrank_bot, finrank_span_singleton hfne,
      hQdim] at hdim
    omega
  have hsupLe : Q ⊔ F ≤ K := by
    exact sup_le hQleK ((Submodule.span_singleton_le_iff_mem f K).mpr hfK)
  have hsupEq : Q ⊔ F = K := by
    apply Submodule.eq_of_le_of_finrank_eq hsupLe
    rw [hsupDim, hKdim]
  refine ⟨{
    ell := ell
    ell_ne_zero := hell
    cofactor := a
    quadratic_factor := hqa
    cofactor_linearIndependent := haLI
    cubic := f
    cubic_mem := hfK
    cubic_not_pairRange := hfQ
    cubicKernel_eq := ?_ }⟩
  simpa [q, Q, K, F] using hsupEq.symm

end TernarySextic
