import TernarySextic.TernarySexticProof.LocalSyzygyGluing
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- A selector for one maximal ideal of a ring with finite maximal spectrum:
it is one at that residue and zero at every other residue. -/
theorem exists_maximalIdeal_selector
    {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    (m : MaximalSpectrum R) :
    ∃ s : R,
      s - 1 ∈ m.asIdeal ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m → s ∈ m'.asIdeal := by
  classical
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let Others := {m' : MaximalSpectrum R // m' ≠ m}
  have hfactor : ∀ j : Others, ∃ a : R,
      a ∈ j.1.asIdeal ∧ a - 1 ∈ m.asIdeal := by
    intro j
    have hcoprime : m.asIdeal ⊔ j.1.asIdeal = ⊤ :=
      m.isMaximal.coprime_of_ne j.1.isMaximal (by
        intro heq
        apply j.2
        exact MaximalSpectrum.ext heq.symm)
    have hone : (1 : R) ∈ m.asIdeal ⊔ j.1.asIdeal := by
      rw [hcoprime]
      exact Submodule.mem_top
    obtain ⟨b, hb, a, ha, hba⟩ := Submodule.mem_sup.mp hone
    refine ⟨a, ha, ?_⟩
    have : a - 1 = -b := by
      rw [← hba]
      ring
    rw [this]
    exact m.asIdeal.neg_mem hb
  choose a haOther haOne using hfactor
  let s : R := ∏ j : Others, a j
  refine ⟨s, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    have haQuot : ∀ j : Others,
        Ideal.Quotient.mk m.asIdeal (a j) = 1 := by
      intro j
      apply sub_eq_zero.mp
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (haOne j)
    simp [s, haQuot]
  · intro m' hm'
    let j : Others := ⟨m', hm'⟩
    change (∏ k : Others, a k) ∈ m'.asIdeal
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j)]
    exact m'.asIdeal.mul_mem_right _ (haOther j)

/-- Selector multiplication upgrades a raw exact lift at one residue into
a lift supported away from every other maximal ideal. -/
theorem exists_selector_supported_lift
    {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    (S : Submodule R (Fin 5 → R))
    (m : MaximalSpectrum R)
    (d : Fin 5 → R ⧸ m.asIdeal)
    (hlift : ∃ e : Fin 5 → R,
      e ∈ S ∧ maximalResidueVector m e = d) :
    ∃ e : Fin 5 → R,
      e ∈ S ∧ maximalResidueVector m e = d ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m →
          ∀ i : Fin 5, e i ∈ m'.asIdeal := by
  obtain ⟨e, heS, heResidue⟩ := hlift
  obtain ⟨s, hsOne, hsOff⟩ := exists_maximalIdeal_selector m
  refine ⟨s • e, S.smul_mem s heS, ?_, ?_⟩
  · funext i
    have hsQuot : Ideal.Quotient.mk m.asIdeal s = 1 := by
      apply sub_eq_zero.mp
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hsOne
    change Ideal.Quotient.mk m.asIdeal (s * e i) = d i
    rw [map_mul, hsQuot, one_mul]
    exact congrFun heResidue i
  · intro m' hm' i
    change s * e i ∈ m'.asIdeal
    exact m'.asIdeal.mul_mem_right _ (hsOff m' hm')

/-- Family form of `exists_selector_supported_lift`, ready to feed directly
to local nonisotropic relation gluing. -/
theorem selector_supported_lifts_of_raw_lifts
    {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    (S : Submodule R (Fin 5 → R))
    (W : ∀ m : MaximalSpectrum R,
      Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal))
    (hraw : ∀ (m : MaximalSpectrum R)
      (d : Fin 5 → R ⧸ m.asIdeal), d ∈ W m →
      ∃ e : Fin 5 → R,
        e ∈ S ∧ maximalResidueVector m e = d) :
    ∀ (m : MaximalSpectrum R)
      (d : Fin 5 → R ⧸ m.asIdeal), d ∈ W m →
      ∃ e : Fin 5 → R,
        e ∈ S ∧ maximalResidueVector m e = d ∧
          ∀ m' : MaximalSpectrum R, m' ≠ m →
            ∀ i : Fin 5, e i ∈ m'.asIdeal := by
  intro m d hd
  exact exists_selector_supported_lift S m d (hraw m d hd)

end TernarySextic
