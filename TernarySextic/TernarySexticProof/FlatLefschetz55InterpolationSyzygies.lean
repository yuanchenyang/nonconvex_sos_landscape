import TernarySextic.TernarySexticProof.ApolarHilbertBurch55
import TernarySextic.TernarySexticProof.Catalecticant
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationLinear

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The first dimension step in the flat `(5,5)` interpolation branch.

At a first-order critical point every factor cubic belongs to the middle
apolar kernel.  Consequently every linear syzygy product lands in the
degree-four apolar kernel.  In the `(5,5)` Hilbert case that target kernel
has dimension ten, whereas five linear coefficients have dimension
fifteen.  Rank-nullity therefore supplies at least five independent honest
global linear syzygies.  Later residue calculations can work with this
five-dimensional source rather than the full polynomial kernel. -/

/-- Linear multiples of the five factor cubics land in the quartic apolar
kernel at every first-order critical point. -/
theorem factorLinearSyzygyMap_range_le_quarticApolarKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u) :
    LinearMap.range (factorLinearSyzygyMap u hu) ≤
      leftApolarKernel (residualFunctional B p u) 4 2 := by
  rintro _ ⟨s, rfl⟩
  change (∑ i : Fin 5,
    formMul (admissiblePointCubics u hu i) (s i)) ∈
      leftApolarKernel (residualFunctional B p u) 4 2
  exact Submodule.sum_mem _ fun i _hi ↦
    formMul_mem_leftApolarKernel
      (admissiblePointCubics u hu i) (s i)
      ((mem_leftApolarKernel_iff_mem_catalecticantKernel).2
        (spanU_le_catalecticantKernel hu hfocp
          (Submodule.subset_span ⟨i, rfl⟩)))

/-- In the flat rank-five numerical branch the space of honest global
linear syzygies has dimension at least five. -/
theorem five_le_finrank_factorLinearSyzygyKernel_of_hilbert_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 5) :
    5 ≤ Module.finrank ℝ
      (LinearMap.ker (factorLinearSyzygyMap u hu)) := by
  let T := factorLinearSyzygyMap u hu
  change 5 ≤ Module.finrank ℝ (LinearMap.ker T)
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 10 := by
    exact (Submodule.finrank_mono
      (factorLinearSyzygyMap_range_le_quarticApolarKernel hu hfocp)).trans_eq
        (finrank_leftApolarKernel_four_of_hilbert_eq_five h2)
  have hrankNullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain] at hrankNullity
  omega

/-- A convenient five-generator package for the linear-syzygy kernel. -/
structure Flat55FactorLinearSyzygyData
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) where
  syzygy : Fin 5 → LinearMap.ker (factorLinearSyzygyMap u hu)
  linearIndependent : LinearIndependent ℝ syzygy

/-- Rank-nullity chooses five independent honest global linear syzygies. -/
theorem exists_flat55FactorLinearSyzygyData
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 5) :
    Nonempty (Flat55FactorLinearSyzygyData u hu) := by
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank
    (five_le_finrank_factorLinearSyzygyKernel_of_hilbert_five hu hfocp h2)
  exact ⟨⟨s, hs⟩⟩

end TernarySextic
