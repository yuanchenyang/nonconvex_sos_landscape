import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationLinearFiber
import TernarySextic.TernarySexticProof.QuadraticPairDegreeFour

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The exact global linear-syzygy equations in the coprime `(4,4)`
branch.

If the five cubics have cofactor columns
`u_i = q_0 a_{i0} + q_1 a_{i1}`, multiplying them by linear forms `s_i`
first produces the two quadratic rows

`(sum_i a_{i0}s_i, sum_i a_{i1}s_i)`.

For a coprime pair of quadrics, the original degree-four sum vanishes
precisely when these two rows form the scalar Koszul relation
`c (q_1,-q_0)`.  This file records that equivalence as an equality of
submodules.  In particular, the local interpolation problem can work with
the two symmetric quadratic rows without replacing genuine syzygies by
arbitrary pointwise cofactor relations. -/

/-- The two quadratic rows obtained by multiplying a five-column linear
cofactor matrix by five linear coefficients. -/
def quadraticCofactorRowMap
    (a : Fin 5 → Fin 2 → Form 1) :
    (Fin 5 → Form 1) →ₗ[ℝ] (Fin 2 → Form 2) where
  toFun s j := ∑ i : Fin 5, formMul (a i j) (s i)
  map_add' := by
    intro s t
    funext j
    simp only [Pi.add_apply, formMul_add_right,
      Finset.sum_add_distrib]
  map_smul' := by
    intro r s
    funext j
    simp only [Pi.smul_apply, formMul_smul_right,
      Finset.smul_sum, RingHom.id_apply]

@[simp] theorem quadraticCofactorRowMap_apply
    (a : Fin 5 → Fin 2 → Form 1)
    (s : Fin 5 → Form 1) (j : Fin 2) :
    quadraticCofactorRowMap a s j =
      ∑ i : Fin 5, formMul (a i j) (s i) := rfl

/-- Expanding a quadratic-pair presentation before taking a linear
syzygy is the same as first forming its two quadratic cofactor rows. -/
theorem indexedFormMulMap_quadraticPair_eq_rows
    (q : Fin 2 → Form 2) (a : Fin 5 → Fin 2 → Form 1)
    (u : Fin 5 → Form 3)
    (hu : ∀ i, quadraticPairProductMap q (a i) = u i)
    (s : Fin 5 → Form 1) :
    indexedFormMulMap u s =
      quadraticPairQuadraticProductMap q
        (quadraticCofactorRowMap a s) := by
  apply Subtype.ext
  have hui (i : Fin 5) :
      (u i).1 = (q 0).1 * (a i 0).1 +
        (q 1).1 * (a i 1).1 := by
    have hval := congrArg Subtype.val (hu i).symm
    simpa [quadraticPairProductMap, formMul] using hval
  change
    (∑ i : Fin 5, (u i).1 * (s i).1) =
      (q 0).1 * ∑ i : Fin 5, (a i 0).1 * (s i).1 +
        (q 1).1 * ∑ i : Fin 5, (a i 1).1 * (s i).1
  simp_rw [hui]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- For a coprime quadratic pair, genuine global linear syzygies are
exactly the inverse image of its scalar Koszul line under the quadratic-row
map. -/
theorem ker_indexedFormMulMap_quadraticPair
    {q : Fin 2 → Form 2} {a : Fin 5 → Fin 2 → Form 1}
    {u : Fin 5 → Form 3}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hu : ∀ i, quadraticPairProductMap q (a i) = u i) :
    LinearMap.ker (indexedFormMulMap u) =
      (ℝ ∙ quadraticPairQuadraticKoszul q).comap
        (quadraticCofactorRowMap a) := by
  ext s
  rw [LinearMap.mem_ker, Submodule.mem_comap,
    ← quadraticPairQuadraticProductMap_ker hqLI hnoCommon,
    LinearMap.mem_ker]
  rw [indexedFormMulMap_quadraticPair_eq_rows q a u hu s]

/-- The preceding kernel identity for the canonical cofactors chosen for
five cubics in the range of the quadratic-pair product map. -/
theorem ker_indexedFormMulMap_quadraticPairCofactors
    {q : Fin 2 → Form 2} {u : Fin 5 → Form 3}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q)) :
    LinearMap.ker (indexedFormMulMap u) =
      (ℝ ∙ quadraticPairQuadraticKoszul q).comap
        (quadraticCofactorRowMap
          (quadraticPairCofactors q u hu)) := by
  exact ker_indexedFormMulMap_quadraticPair hqLI hnoCommon
    (fun i ↦ quadraticPairProductMap_cofactors q u hu i)

/-! A small duality lemma used to extract the cofactor-hyperplane normal
from a functional annihilating all five cofactor columns. -/

/-- Over a field, a functional whose kernel contains the kernel of a
nonzero functional is a scalar multiple of that functional. -/
theorem dual_eq_smul_of_ker_le_ker
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L F : V →ₗ[K] K) (hL : L ≠ 0)
    (hker : LinearMap.ker L ≤ LinearMap.ker F) :
    ∃ c : K, F = c • L := by
  have hex : ∃ v : V, L v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL
    ext v
    exact hall v
  obtain ⟨v, hv⟩ := hex
  refine ⟨F v / L v, ?_⟩
  ext x
  let z : V := x - (L x / L v) • v
  have hzL : z ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    change L (x - (L x / L v) • v) = 0
    rw [map_sub, map_smul]
    change L x - (L x / L v) * L v = 0
    field_simp
    ring
  have hzF : F z = 0 := LinearMap.mem_ker.mp (hker hzL)
  change F (x - (L x / L v) • v) = 0 at hzF
  rw [map_sub, map_smul] at hzF
  change F x - (L x / L v) * F v = 0 at hzF
  change F x = (F v / L v) * L x
  calc
    F x = (L x / L v) * F v := sub_eq_zero.mp hzF
    _ = (F v / L v) * L x := by field_simp

end TernarySextic
