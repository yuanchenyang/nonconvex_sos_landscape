import TernarySextic.TernarySexticProof.HessianNullUniversalResidues

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Finite spanning tests for universal cubic-syzygy classes

The universal cubic-syzygy module is defined by exact realizability after
multiplication by every element of the flat operator algebra.  In ranks two
and three that infinite-looking condition can be checked on any real
spanning family of the algebra.  This is the finite linear-algebra interface
needed by explicit normal-form and obstruction calculations. -/

/-- A basis of the flat operator algebra indexed by its prescribed middle
Hilbert value.  This turns the abstract spanning-family criterion below into
a test with exactly two vectors in the `(2,2)` branch and three vectors in
the `(3,3)` branch. -/
def flatOperatorAlgebraFinBasisOfHilbertValue
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) {n : ℕ}
    (hn : apolarHilbertValue lambda 2 4 = n) :
    Module.Basis (Fin n) ℝ (FlatOperatorAlgebra hflat) := by
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  exact Module.finBasisOfFinrankEq ℝ (FlatOperatorAlgebra hflat) (by
      rw [finrank_flatOperatorAlgebra hflat, hn])

/-- The Hilbert-value-indexed flat algebra basis spans the whole algebra. -/
theorem span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) {n : ℕ}
    (hn : apolarHilbertValue lambda 2 4 = n) :
    Submodule.span ℝ
        (Set.range (flatOperatorAlgebraFinBasisOfHilbertValue hflat hn)) = ⊤ :=
  (flatOperatorAlgebraFinBasisOfHilbertValue hflat hn).span_eq

/-- Exactness after multiplication by a real spanning family implies
exactness after multiplication by every element of the flat algebra. -/
theorem mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {ι : Type*} (g : ι → FlatOperatorAlgebra hflat)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hgc : ∀ j : ι, (fun i ↦ g j * c i) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    c ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  have hr : r ∈ Submodule.span ℝ (Set.range g) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hgc j
  | zero =>
      simpa only [zero_mul, Pi.zero_apply] using
        (flatCubicSyzygyClassSpace hflat u hu).zero_mem
  | add x y _hx _hy hxMem hyMem =>
      have hadd :=
        (flatCubicSyzygyClassSpace hflat u hu).add_mem hxMem hyMem
      simpa only [add_mul, Pi.add_apply] using hadd
  | smul a x _hx hxMem =>
      have hsmul :=
        (flatCubicSyzygyClassSpace hflat u hu).smul_mem a hxMem
      simpa only [Pi.smul_apply, Algebra.smul_mul_assoc] using hsmul

/-- If a real spanning family preserves every honest exact syzygy class,
then the honest class space is already the universal module. -/
theorem universalFlatCubicSyzygySubmodule_eq_classSpace_of_span_stable
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {ι : Type*} (g : ι → FlatOperatorAlgebra hflat)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (hstable : ∀ (c : Fin 5 → FlatOperatorAlgebra hflat),
      c ∈ flatCubicSyzygyClassSpace hflat u hu →
        ∀ j : ι, (fun i ↦ g j * c i) ∈
          flatCubicSyzygyClassSpace hflat u hu) :
    (universalFlatCubicSyzygySubmodule hflat u hu).restrictScalars ℝ =
      flatCubicSyzygyClassSpace hflat u hu := by
  apply le_antisymm
  · intro c hc
    have hcOne := hc (1 : FlatOperatorAlgebra hflat)
    simpa only [one_mul] using hcOne
  · intro c hc
    exact mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
      hu ell hflat g hspan c (hstable c hc)

/-- A finite spanning test which directly supplies the faithful local
nonvanishing boundary used by the rank-two and rank-three endpoints. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_span_stable_classes
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {ι : Type*} (g : ι → FlatOperatorAlgebra hflat)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (hstable : ∀ (c : Fin 5 → FlatOperatorAlgebra hflat),
      c ∈ flatCubicSyzygyClassSpace hflat u hu →
        ∀ j : ι, (fun i ↦ g j * c i) ∈
          flatCubicSyzygyClassSpace hflat u hu)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
        c ∈ flatCubicSyzygyClassSpace hflat u hu ∧
          maximalResidueVector m c ≠ 0) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  have heq :=
    universalFlatCubicSyzygySubmodule_eq_classSpace_of_span_stable
      hu ell hflat g hspan hstable
  intro m
  obtain ⟨c, hc, hcne⟩ := hlocal m
  let d := maximalResidueVector m c
  refine ⟨d, ?_, hcne⟩
  apply Submodule.subset_span
  refine ⟨⟨c, ?_⟩, rfl⟩
  have : c ∈
      (universalFlatCubicSyzygySubmodule hflat u hu).restrictScalars ℝ := by
    rw [heq]
    exact hc
  exact this

/-- Pointwise finite test: for each maximal residue it is enough to find one
coefficient vector with nonzero residue whose products by a real spanning
family are honest exact syzygy classes.  No stability of the whole honest
class space is required. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_local_span_mul_classes
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {ι : Type*} (g : ι → FlatOperatorAlgebra hflat)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m c ≠ 0 ∧
          ∀ j : ι, (fun i ↦ g j * c i) ∈
            flatCubicSyzygyClassSpace hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨c, hcne, hc⟩ := hlocal m
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
      hu ell hflat g hspan c hc
  refine ⟨maximalResidueVector m c, ?_, hcne⟩
  apply Submodule.subset_span
  exact ⟨⟨c, hcUniversal⟩, rfl⟩

/-- Concrete finite form of the local lifting criterion.  When the flat
Hilbert value is `n`, it is enough to lift the products by the `n` elements
of a fixed real basis of the flat algebra. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_finBasis_mul_classes
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    {n : ℕ}
    (hn : apolarHilbertValue (residualFunctional B p u) 2 4 = n)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
        maximalResidueVector m c ≠ 0 ∧
          ∀ j : Fin n,
            (fun i ↦
              flatOperatorAlgebraFinBasisOfHilbertValue hflat hn j * c i) ∈
              flatCubicSyzygyClassSpace hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  exact hasNonzeroUniversalFlatCubicSyzygyResidues_of_local_span_mul_classes
    hu ell hflat
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat hn)
      (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat hn)
      hlocal

end TernarySextic
