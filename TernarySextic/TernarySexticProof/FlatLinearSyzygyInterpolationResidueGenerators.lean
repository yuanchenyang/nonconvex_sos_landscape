import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationLinear

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! A generator-level description of the residue spaces of the stable
linear-syzygy module.

The global module is generated over the flat algebra by reductions of
honest real linear syzygies.  After passage to a maximal residue field, its
residue span is therefore exactly the residue-field span of those same
generators.  Recording this equality lets the local `(4,4)` calculation
work solely with evaluations of the ordinary polynomial linear-syzygy
kernel. -/

/-! First isolate the span calculation over an arbitrary commutative
ring.  Keeping its source ring abstract gives the quotient construction a
single canonical instance path. -/

/-- Residue-field span of a family of vectors over a commutative ring. -/
def residueSpanOfGenerators
    {R ι : Type*} [CommRing R]
    (g : ι → Fin 5 → R) (m : MaximalSpectrum R) :
    Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal) := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  exact Submodule.span (R ⧸ m.asIdeal)
    (Set.range fun i ↦ maximalResidueVector m (g i))

/-- Reduction commutes with taking the span of a family: coefficients in
the source ring simply reduce to coefficients in the maximal residue
field. -/
theorem residueSpan_span_range_eq_residueSpanOfGenerators
    {R ι : Type*} [CommRing R]
    (g : ι → Fin 5 → R) (m : MaximalSpectrum R) :
    residueSpanOfSubmodule (Submodule.span R (Set.range g)) m =
      residueSpanOfGenerators g m := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro d ⟨c, rfl⟩
    have hresidue : ∀ x : Fin 5 → R,
        x ∈ Submodule.span R (Set.range g) →
          maximalResidueVector m x ∈ residueSpanOfGenerators g m := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact Submodule.subset_span ⟨i, rfl⟩
      | zero =>
          have hzero : maximalResidueVector m (0 : Fin 5 → R) = 0 := by
            funext i
            rfl
          exact hzero.symm ▸ (residueSpanOfGenerators g m).zero_mem
      | add x y _hx _hy hxMem hyMem =>
          have hadd := (residueSpanOfGenerators g m).add_mem hxMem hyMem
          simpa [maximalResidueVector] using hadd
      | smul r x _hx hxMem =>
          have hsmul := (residueSpanOfGenerators g m).smul_mem
            (Ideal.Quotient.mk m.asIdeal r) hxMem
          simpa [maximalResidueVector, Pi.smul_apply, smul_eq_mul] using hsmul
    exact hresidue c c.2
  · apply Submodule.span_le.2
    rintro d ⟨i, rfl⟩
    apply Submodule.subset_span
    let c : Submodule.span R (Set.range g) :=
      ⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨c, rfl⟩

/-- Residue-field span of the reductions of the honest global linear
syzygies themselves (before taking their flat-algebra span). -/
def flatLinearSyzygyGeneratorResidueSpan
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
  residueSpanOfGenerators
    (fun s : LinearMap.ker (factorLinearSyzygyMap u hu) ↦
      flatRhoOneVector hflat (s : Fin 5 → Form 1)) m

/-- Taking the flat-algebra span globally and then the residue-field span
locally introduces no additional residue vectors beyond the
residue-field span of the original linear-syzygy generators. -/
theorem residueSpan_flatLinearSyzygySubmodule_eq_generatorSpan
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    residueSpanOfSubmodule (flatLinearSyzygySubmodule hflat u hu) m =
      flatLinearSyzygyGeneratorResidueSpan hflat u hu m := by
  exact residueSpan_span_range_eq_residueSpanOfGenerators
    (fun s : LinearMap.ker (factorLinearSyzygyMap u hu) ↦
      flatRhoOneVector hflat (s : Fin 5 → Form 1)) m

/-- It is enough to prove local nonisotropy directly in the span of
evaluations of honest global linear syzygies. -/
theorem hasNonisotropicFlatLinearSyzygyResidues_of_generators
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
        d ∈ flatLinearSyzygyGeneratorResidueSpan hflat u hu m ∧
          coefficientSumSq d ≠ 0) :
    HasNonisotropicFlatLinearSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨d, hd, hdSq⟩ := hlocal m
  refine ⟨d, ?_, hdSq⟩
  rw [residueSpan_flatLinearSyzygySubmodule_eq_generatorSpan]
  exact hd

end TernarySextic
