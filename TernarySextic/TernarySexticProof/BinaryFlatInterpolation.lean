import TernarySextic.TernarySexticProof.BinaryFlatLefschetz
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Binary flat interpolation: the honest cubic-syzygy interface

The binary flat pairs `(2,2)` and `(3,3)` have flat Lefschetz forms, but
the reductions of their *linear* syzygies need not contain a nonisotropic
vector at a nonreal residue.  Accordingly the valid interface for these
branches is the universal degree-three syzygy module, not an unconditional
claim about the smaller linear-syzygy module.

This file records two facts which are independent of the remaining binary
complete-intersection calculation:

* the SOCP inequality is nonnegative on the sum-of-squares weight of every
  honest cubic syzygy class (and hence on the universal stable module);
* once local nonisotropy of that honest universal module is established,
  the already-proved binary Lefschetz theorems give the complete graded
  interpolation presentation in either flat binary Hilbert pair.

Thus the only missing binary-local input is explicitly the residue theorem
for the honest universal module; no base-change assertion for arbitrary
pointwise two-row relations is hidden in the statements below. -/

/-- The second-order inequality is nonnegative on the coordinate square
weight of every class represented by an honest cubic-coefficient syzygy.

This is the precise SOCP consequence available before constructing a unit
weight.  It deliberately concerns `flatCubicSyzygyClassSpace`, whose members
come with an exact polynomial syzygy, rather than a kernel obtained only
after reduction to a residue field. -/
theorem flatOperatorTau_coefficientSumSq_nonnegative_of_cubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ flatCubicSyzygyClassSpace hflat u hu) :
    0 ≤ flatOperatorTau hflat (coefficientSumSq c) := by
  obtain ⟨f, hfKernel, hfRho⟩ := hc
  let v : RankFiveVec := fun i ↦ (f i).1
  have hv : IsAdmissibleDirection v := by
    intro i
    exact (f i).2
  have hA : A u v = 0 := by
    change indexedFormMulMap (admissiblePointCubics u hu) f = 0 at hfKernel
    have hval := congrArg Subtype.val hfKernel
    simpa [A, indexedFormMulMap, admissiblePointCubics, v, formMul] using hval
  have hhess : 0 ≤ hessianTerm B p u v := hsocp.2 v hv
  have hsigma : 0 ≤ B (sigma v) (residual p u) := by
    simpa [hessianTerm, hA] using hhess
  calc
    0 ≤ B (sigma v) (residual p u) := hsigma
    _ = ∑ i : Fin 5, B ((v i) ^ 2) (residual p u) := by
      simp [sigma]
    _ = ∑ i : Fin 5,
        flatOperatorTau hflat
          (flatRhoThree hflat (f i) * flatRhoThree hflat (f i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      simpa [v, pow_two, residualFunctional_apply] using
        (flatOperatorTau_rhoThree_mul hflat (f i) (f i)).symm
    _ = ∑ i : Fin 5, flatOperatorTau hflat ((c i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _hi
      have hci : c i = flatRhoThree hflat (f i) := by
        simpa [flatRhoThreeVector] using (congrFun hfRho i).symm
      rw [hci, pow_two]
      rfl
    _ = flatOperatorTau hflat (coefficientSumSq c) := by
      simp [coefficientSumSq]

/-- In particular, the SOCP inequality is nonnegative on every member of
the stable universal cubic-syzygy module. -/
theorem flatOperatorTau_coefficientSumSq_nonnegative_of_mem_universal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ universalFlatCubicSyzygySubmodule hflat u hu) :
    0 ≤ flatOperatorTau hflat (coefficientSumSq c) := by
  apply flatOperatorTau_coefficientSumSq_nonnegative_of_cubicSyzygyClass
    hu hsocp ell hflat c
  have hcOne := hc (1 : FlatOperatorAlgebra hflat)
  simpa using hcOne

/-- Conditional binary `(2,2)` endpoint with the exact remaining local
input exposed: honest universal cubic-syzygy residues are nonisotropic.
The theorem chooses the already-constructed binary flat Lefschetz form and
returns the projectively safe interpolation presentation. -/
theorem nonempty_binaryFlat22_gradedApolarInterpolationPresentation_of_universalResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 2)
    (hlocal : ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat) :
    Nonempty (GradedApolarInterpolationPresentation B p u) := by
  obtain ⟨ell, hflat⟩ := exists_binary_flatLefschetzForm_22
    (residualFunctional B p u) h1 h2 h3
  let D : FlatSyzygyInterpolationData B p u ell hflat :=
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat (hlocal ell hflat)
  exact ⟨D.toGradedApolarInterpolationPresentation⟩

/-- Conditional binary `(3,3)` endpoint with the exact remaining local
input exposed. -/
theorem nonempty_binaryFlat33_gradedApolarInterpolationPresentation_of_universalResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (hlocal : ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
        HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat) :
    Nonempty (GradedApolarInterpolationPresentation B p u) := by
  obtain ⟨ell, hflat⟩ := exists_binary_flatLefschetzForm_33
    (residualFunctional B p u) h1 h2 h3
  let D : FlatSyzygyInterpolationData B p u ell hflat :=
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat (hlocal ell hflat)
  exact ⟨D.toGradedApolarInterpolationPresentation⟩

end TernarySextic
