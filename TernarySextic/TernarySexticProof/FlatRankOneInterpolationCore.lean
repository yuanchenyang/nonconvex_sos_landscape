import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationUniversal
import TernarySextic.TernarySexticProof.GcdFreeFlatLefschetzRankOne

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! In a one-dimensional flat operator algebra every algebra multiplier is
a real scalar.  Consequently one nonzero exact cubic-syzygy class already
has the full stability required by the universal interpolation module. -/

/-- The scalar embedding exhausts a rank-one flat operator algebra. -/
theorem flatOperatorAlgebra_algebraMap_surjective_of_hilbert_one
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 1) :
    Function.Surjective
      (algebraMap ℝ (FlatOperatorAlgebra hflat)) := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  have hRdim : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 1 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  have hRnotSubsingleton : ¬ Subsingleton (FlatOperatorAlgebra hflat) := by
    intro hsub
    letI : Subsingleton (FlatOperatorAlgebra hflat) := hsub
    have hz : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  letI : Nontrivial (FlatOperatorAlgebra hflat) :=
    not_subsingleton_iff_nontrivial.mp hRnotSubsingleton
  intro r
  obtain ⟨a, ha⟩ :=
    (finrank_eq_one_iff_of_nonzero'
      (1 : FlatOperatorAlgebra hflat) one_ne_zero).mp hRdim r
  refine ⟨a, ?_⟩
  simpa only [Algebra.smul_def, mul_one] using ha

/-- Over a rank-one flat algebra, every represented exact cubic syzygy is
automatically stable under all algebra multipliers. -/
theorem flatCubicSyzygyClassSpace_le_universal_of_hilbert_one
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ flatCubicSyzygyClassSpace hflat u hu) :
    c ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  obtain ⟨a, ha⟩ :=
    flatOperatorAlgebra_algebraMap_surjective_of_hilbert_one hflat h2 r
  have hsmul :=
    (flatCubicSyzygyClassSpace hflat u hu).smul_mem a hc
  change (fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) a * c i) ∈
    flatCubicSyzygyClassSpace hflat u hu at hsmul
  simpa only [ha] using hsmul

/-- In the rank-one flat algebra, one nonzero represented syzygy class has
a unit coordinate sum of squares and therefore supplies all interpolation
data.  Thus the remaining rank-one problem is exactly the existence of one
exact cubic syzygy with nonzero flat class. -/
def flatSyzygyInterpolationData_of_rankOne_nonzeroCubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ flatCubicSyzygyClassSpace hflat u hu)
    (hcne : c ≠ 0) :
    FlatSyzygyInterpolationData B p u ell hflat := by
  have hsurj :=
    flatOperatorAlgebra_algebraMap_surjective_of_hilbert_one hflat h2
  choose a ha using fun i : Fin 5 ↦ hsurj (c i)
  have hane : a ≠ 0 := by
    intro hazero
    apply hcne
    funext i
    rw [← ha i, congrFun hazero i]
    simp
  let s : ℝ := ∑ i : Fin 5, (a i) ^ 2
  have hspos : 0 < s := by
    exact sum_sq_pos_of_ne_zero a hane
  have hsne : s ≠ 0 := ne_of_gt hspos
  let zInv : FlatOperatorAlgebra hflat :=
    algebraMap ℝ (FlatOperatorAlgebra hflat) s⁻¹
  have hsum : coefficientSumSq c =
      algebraMap ℝ (FlatOperatorAlgebra hflat) s := by
    calc
      coefficientSumSq c =
          ∑ i : Fin 5,
            (algebraMap ℝ (FlatOperatorAlgebra hflat) (a i)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact congrArg (fun x ↦ x ^ 2) (ha i).symm
      _ = algebraMap ℝ (FlatOperatorAlgebra hflat)
          (∑ i : Fin 5, (a i) ^ 2) := by simp
      _ = algebraMap ℝ (FlatOperatorAlgebra hflat) s := rfl
  have hz : zInv * coefficientSumSq c = 1 := by
    rw [hsum]
    change algebraMap ℝ (FlatOperatorAlgebra hflat) s⁻¹ *
      algebraMap ℝ (FlatOperatorAlgebra hflat) s = 1
    rw [← map_mul, inv_mul_cancel₀ hsne, map_one]
  have hcUniversal :
      c ∈ universalFlatCubicSyzygySubmodule hflat u hu :=
    flatCubicSyzygyClassSpace_le_universal_of_hilbert_one
      hu ell hflat h2 c hc
  exact
    { c := c
      zInv := zInv
      zInv_mul_sum_sq := hz
      interpolate := fun r ↦
        exists_cubicSyzygy_of_mem_universalFlatCubicSyzygySubmodule
          hu ell hflat c hcUniversal r }

end TernarySextic
