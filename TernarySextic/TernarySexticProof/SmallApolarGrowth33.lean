import TernarySextic.TernarySexticProof.FlatLefschetz33

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! The special Hilbert-growth bound at the `(3,3)` endpoint. -/

/-- In essential dimension three, a degree-two Hilbert value of three
forces the middle Hilbert value to be at most three.  Indeed, the three
quadratic apolar generators are primitive.  Three independent linear
syzygies would contain two independent rows with nonzero homogeneous
cross product; Hilbert--Burch descent then says that every linear syzygy
lies in their real span, contradicting independence.  Thus the linear
syzygy space has dimension at most two, so the quadratic generators have
at least seven independent cubic multiples. -/
theorem apolarHilbertValue_three_three_le_three_of_one_five_eq_three_of_two_four_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    apolarHilbertValue lambda 3 3 ≤ 3 := by
  let q := degreeTwoApolarQuadrics33 lambda h2
  let T := quadricLinearRelationMap q
  have hqLI : LinearIndependent ℝ q :=
    degreeTwoApolarQuadrics33_linearIndependent lambda h2
  have hker : Module.finrank ℝ (LinearMap.ker T) ≤ 2 := by
    by_contra hnot
    have hthree : 3 ≤ Module.finrank ℝ (LinearMap.ker T) := by omega
    obtain ⟨sK, hsK⟩ := exists_linearIndependent_of_le_finrank hthree
    let s : Fin 3 → (Fin 3 → Form 1) := fun j ↦ (sK j).1
    have hsLI : LinearIndependent ℝ s := by
      have hmapped := hsK.map' (LinearMap.ker T).subtype
        (LinearMap.ker T).ker_subtype
      simpa [s, Function.comp_def] using hmapped
    let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
    let rows : Fin 2 → (Fin 3 → Form 1) := fun j ↦ s (e j)
    have hrowsLI : LinearIndependent ℝ rows :=
      hsLI.comp e e.injective
    have hrowsRel : ∀ j : Fin 2,
        quadricLinearRelationMap q (rows j) = 0 := by
      intro j
      exact (sK (e j)).2
    have hcross : koszulCross3
        (fun i ↦ homogenizeForm (rows 0 i))
        (fun i ↦ homogenizeForm (rows 1 i)) ≠ 0 :=
      homogenized_syzygy_cross_ne_zero_of_independent_relations
        hqLI hrowsLI hrowsRel
    have hwRel : quadricLinearRelationMap q (s 2) = 0 :=
      (sK 2).2
    have hwSpan : s 2 ∈ Submodule.span ℝ (Set.range rows) :=
      taggedLinearSyzygy_mem_span_of_primitive hqLI hrowsRel hcross
        (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2) hwRel
    have hwNotSpan :=
      (linearIndependent_iff_notMem_span.mp hsLI) (2 : Fin 3)
    apply hwNotSpan
    refine (Submodule.span_mono ?_) hwSpan
    rintro _ ⟨j, rfl⟩
    refine ⟨e j, ?_, rfl⟩
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]
    intro heq
    have hval := congrArg Fin.val heq
    simp [e] at hval
    omega
  have hrangeLower : 7 ≤ Module.finrank ℝ (LinearMap.range T) := by
    have hrankNullity := T.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 3 → Form 1) = 9 := by
      rw [Module.finrank_pi_fintype]
      simp [finrank_form_one]
    rw [hdomain] at hrankNullity
    omega
  have hrangeLe : LinearMap.range T ≤ leftApolarKernel lambda 3 3 := by
    exact quadricLinearRelationMap_range_le_apolarKernel
      (degreeTwoApolarQuadrics33_mem lambda h2)
  have hkernelLower : 7 ≤
      Module.finrank ℝ (leftApolarKernel lambda 3 3) :=
    hrangeLower.trans (Submodule.finrank_mono hrangeLe)
  have hrankNullity :=
    (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  change apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) =
        Module.finrank ℝ (Form 3) at hrankNullity
  rw [finrank_form_three] at hrankNullity
  omega

end TernarySextic
