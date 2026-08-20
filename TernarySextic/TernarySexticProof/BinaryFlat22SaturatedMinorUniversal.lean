import TernarySextic.TernarySexticProof.BinaryFlat22RhoOneSurjective

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Saturated minor syzygies in the flat `(2,2)` branch

After cancelling a common nonzero factor from the cubic
quadratic-linear cofactor minors, the divided three-column relation has
quadratic coefficients.  In Hilbert pair `(2,2)`, every flat-algebra element
has a linear representative, so the degree room left by this cancellation
makes the divided relation universally realizable. -/

/-- Cancelling a common factor from the quadratic-linear pair coefficients
produces an exact quadratic three-column relation. -/
theorem dividedQuadraticLinearMinorRelation_mem_kernel
    (e : Form 1) (q : Form 2)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = formMul e (a t) + formMul q (b t))
    (D : Fin 5 → Fin 5 → Form 2)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5,
      (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1)
    (i j k : Fin 5) :
    threeColumnPairRelation D i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  let F : Fin 5 → Fin 5 → Form 3 :=
    fun r s ↦ quadraticLinearCofactorMinor a b r s
  apply quotient_mem_kernel_of_common_polynomial_factor
    u (threeColumnPairRelation F i j k)
      (threeColumnPairRelation D i j k) h hh
  · exact threeColumnPairRelation_common_polynomial_factor
      F D h hfactor i j k
  · change quadraticLinearMinorSyzygy a b i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u)
    exact quadraticLinearMinorSyzygy_mem_kernel e q a b u hu i j k

/-- The restored divided minor relation belongs to the universal
cubic-syzygy module in Hilbert pair `(2,2)`. -/
theorem flatRhoThreeVector_restored_dividedQuadraticLinearMinor_mem_universal
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (e : Form 1) (q : Form 2)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hu : ∀ t : Fin 5,
      (admissiblePointCubics u huAdm) t =
        formMul e (a t) + formMul q (b t))
    (D : Fin 5 → Fin 5 → Form 2)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5,
      (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1)
    (i j k : Fin 5) :
    flatRhoThreeVector hflat
        (restoreQuadraticCoefficientVector ell
          (threeColumnPairRelation D i j k)) ∈
      universalFlatCubicSyzygySubmodule hflat u huAdm := by
  apply flatRhoThreeVector_restoreQuadratic_mem_universal_of_surjective
    huAdm hflat
  · exact dividedQuadraticLinearMinorRelation_mem_kernel
      e q a b (admissiblePointCubics u huAdm) hu D h hh hfactor i j k
  · exact flatRhoOne_surjective_of_hilbert_one_two hflat h1 h2

end TernarySextic
