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

/-- The range of the indexed linear-coefficient map is exactly the product
of the factor span with all linear forms. -/
theorem factorLinearSyzygyMap_range_eq_submoduleProduct
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    LinearMap.range (factorLinearSyzygyMap u hu) =
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (⊤ : Submodule ℝ (Form 1)) := by
  apply le_antisymm
  · exact range_indexedFormMulMap_le_submoduleProduct
      (admissiblePointCubics u hu)
  · apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 x.1.2
    refine ⟨fun i ↦ c i • (x.2 : Form 1), ?_⟩
    change (∑ i : Fin 5,
      formMul (admissiblePointCubics u hu i)
        (c i • (x.2 : Form 1))) =
      formMul (x.1 : Form 3) (x.2 : Form 1)
    calc
      (∑ i : Fin 5,
          formMul (admissiblePointCubics u hu i)
            (c i • (x.2 : Form 1))) =
          formMul
            (∑ i : Fin 5, c i • admissiblePointCubics u hu i)
            (x.2 : Form 1) := by
        calc
          (∑ i : Fin 5,
              formMul (admissiblePointCubics u hu i)
                (c i • (x.2 : Form 1))) =
              ∑ i : Fin 5, c i •
                formMul (admissiblePointCubics u hu i)
                  (x.2 : Form 1) := by simp
          _ = formMul
              (∑ i : Fin 5, c i • admissiblePointCubics u hu i)
              (x.2 : Form 1) := by
            change (∑ i : Fin 5, c i •
              formMulRight (x.2 : Form 1)
                (admissiblePointCubics u hu i)) =
              formMulRight (x.2 : Form 1)
                (∑ i : Fin 5, c i • admissiblePointCubics u hu i)
            rw [map_sum]
            simp
      _ = formMul (x.1 : Form 3) (x.2 : Form 1) := by
        apply congrArg (fun z : Form 3 ↦ formMul z (x.2 : Form 1))
        simpa [admissiblePointCubics] using hc

/-- In the independent flat `(5,5)` branch, the five factor cubics fill the
entire middle apolar kernel. -/
theorem span_admissiblePointCubics_eq_leftApolarKernel_of_hilbert_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 5) :
    Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) =
      leftApolarKernel (residualFunctional B p u) 3 3 := by
  have hle : Submodule.span ℝ
      (Set.range (admissiblePointCubics u hu)) ≤
      leftApolarKernel (residualFunctional B p u) 3 3 := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact (mem_leftApolarKernel_iff_mem_catalecticantKernel
      (B := B) (p := p) (u := u)
      (q := admissiblePointCubics u hu i)).2
        (spanU_le_catalecticantKernel hu hfocp
          (Submodule.subset_span ⟨i, rfl⟩))
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hliCubic : LinearIndependent ℝ
      (admissiblePointCubics u hu) := by
    simpa [admissiblePointCubics, cubicSubmodule] using
      linearIndependent_uCubic hu hli
  calc
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu))) = 5 := by
      simpa using finrank_span_eq_card hliCubic
    _ = Module.finrank ℝ
        (leftApolarKernel (residualFunctional B p u) 3 3) :=
      (finrank_leftApolarKernel_three_of_hilbert_eq_five h3).symm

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
