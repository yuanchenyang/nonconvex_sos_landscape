import TernarySextic.TernarySexticProof.FlatApolarAlgebraProducts
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationCore
import TernarySextic.TernarySexticProof.QuadraticPairDegreeFour

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The unconditional row-lifting part of flat `(4,4)` interpolation. -/

/-- Cubic representatives of an arbitrary algebra multiple of a cofactor
relation, together with explicit quadratic-pair expressions for both
cubic-times-linear row sums. -/
structure Flat44RowLiftData
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 2 → Form 2) (a : Fin 5 → Fin 2 → Form 1)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (r : FlatOperatorAlgebra hflat) where
  cubic : Fin 5 → Form 3
  rho_cubic : ∀ i : Fin 5,
    flatRhoThree hflat (cubic i) = c i * r
  quadraticCoefficient : Fin 2 → Fin 2 → Form 2
  row_eq : ∀ j : Fin 2,
    (∑ i : Fin 5, formMul (cubic i) (a i j)) =
      quadraticPairQuadraticProductMap q (quadraticCoefficient j)

/-- Every exact algebra-valued two-row relation has the row-lift data once
the degree-four apolar kernel is known to be the quadratic-pair ideal. -/
theorem exists_flat44RowLiftData
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 2 → Form 2) (a : Fin 5 → Fin 2 → Form 1)
    (hfour : LinearMap.range (quadraticPairQuadraticProductMap q) =
      leftApolarKernel lambda 4 2)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : flatCofactorRelationMap a c = 0)
    (r : FlatOperatorAlgebra hflat) :
    Nonempty (Flat44RowLiftData hflat q a c r) := by
  choose f hf using fun i : Fin 5 ↦
    flatRhoThree_surjective hflat (c i * r)
  have hcScaled : flatCofactorRelationMap a (fun i ↦ c i * r) = 0 := by
    funext j
    rw [flatCofactorRelationMap_apply]
    have hcj := congrFun hc j
    rw [flatCofactorRelationMap_apply] at hcj
    change (∑ i : Fin 5, c i * flatRhoOne hflat (a i j)) = 0 at hcj
    calc
      (∑ i : Fin 5, (c i * r) * flatRhoOne hflat (a i j)) =
          (∑ i : Fin 5, c i * flatRhoOne hflat (a i j)) * r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        rw [hcj]
        exact zero_mul r
  have hrow : ∀ j : Fin 2,
      (∑ i : Fin 5, formMul (f i) (a i j)) ∈
        leftApolarKernel lambda 4 2 := by
    intro j
    apply sum_formMul_mem_leftApolarKernel_four_of_flat_relation hflat
    have hj := congrFun hcScaled j
    change (∑ i : Fin 5,
      (c i * r) * flatRhoOne hflat (a i j)) = 0 at hj
    convert hj using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hf i]
  have hrowRange : ∀ j : Fin 2,
      (∑ i : Fin 5, formMul (f i) (a i j)) ∈
        LinearMap.range (quadraticPairQuadraticProductMap q) := by
    intro j
    rw [hfour]
    exact hrow j
  choose b hb using hrowRange
  refine ⟨
    { cubic := f
      rho_cubic := hf
      quadraticCoefficient := b
      row_eq := fun j ↦ ?_ }⟩
  exact (hb j).symm

end TernarySextic
