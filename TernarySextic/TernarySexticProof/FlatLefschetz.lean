import TernarySextic.TernarySexticProof.Apolar
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- Degree-two and degree-three pieces of the apolar quotient. -/
abbrev ApolarPieceTwo (lambda : ApolarFunctional) :=
  Form 2 ⧸ leftApolarKernel lambda 2 4

abbrev ApolarPieceThree (lambda : ApolarFunctional) :=
  Form 3 ⧸ leftApolarKernel lambda 3 3

def apolarPieceTwoMk (lambda : ApolarFunctional) :
    Form 2 →ₗ[ℝ] ApolarPieceTwo lambda :=
  Submodule.mkQ _

def apolarPieceThreeMk (lambda : ApolarFunctional) :
    Form 3 →ₗ[ℝ] ApolarPieceThree lambda :=
  Submodule.mkQ _

/-- Multiplication by a linear form between the middle apolar quotient
pieces. -/
def flatLefschetzMap (lambda : ApolarFunctional) (ell : Form 1) :
    ApolarPieceTwo lambda →ₗ[ℝ] ApolarPieceThree lambda :=
  Submodule.mapQ
    (leftApolarKernel lambda 2 4)
    (leftApolarKernel lambda 3 3)
    (formMulRight ell)
    (by
      intro f hf
      exact formMul_mem_leftApolarKernel f ell hf)

@[simp] theorem flatLefschetzMap_mk
    (lambda : ApolarFunctional) (ell : Form 1) (f : Form 2) :
    flatLefschetzMap lambda ell (apolarPieceTwoMk lambda f) =
      apolarPieceThreeMk lambda (formMul f ell) := rfl

/-- Flat Lefschetz means that multiplication by `ell` identifies the degree
two and degree three apolar pieces. -/
def IsFlatLefschetzForm (lambda : ApolarFunctional) (ell : Form 1) : Prop :=
  Function.Bijective (flatLefschetzMap lambda ell)

/-- The degree-two colon of the cubic apolar kernel by `ell`. -/
def flatApolarColon23 (lambda : ApolarFunctional) (ell : Form 1) :
    Submodule ℝ (Form 2) :=
  (leftApolarKernel lambda 3 3).comap (formMulRight ell)

theorem leftApolarKernel_two_le_flatApolarColon23
    (lambda : ApolarFunctional) (ell : Form 1) :
    leftApolarKernel lambda 2 4 ≤ flatApolarColon23 lambda ell := by
  intro f hf
  exact formMul_mem_leftApolarKernel f ell hf

theorem finrank_apolarPieceTwo_eq_hilbert
    (lambda : ApolarFunctional) :
    Module.finrank ℝ (ApolarPieceTwo lambda) =
      apolarHilbertValue lambda 2 4 := by
  have hquot :=
    (leftApolarKernel lambda 2 4).finrank_quotient_add_finrank
  have hrank := (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
  change Module.finrank ℝ (ApolarPieceTwo lambda) +
      Module.finrank ℝ (leftApolarKernel lambda 2 4) =
      Module.finrank ℝ (Form 2) at hquot
  change apolarHilbertValue lambda 2 4 +
      Module.finrank ℝ (leftApolarKernel lambda 2 4) =
      Module.finrank ℝ (Form 2) at hrank
  omega

theorem finrank_apolarPieceThree_eq_hilbert
    (lambda : ApolarFunctional) :
    Module.finrank ℝ (ApolarPieceThree lambda) =
      apolarHilbertValue lambda 3 3 := by
  have hquot :=
    (leftApolarKernel lambda 3 3).finrank_quotient_add_finrank
  have hrank := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  change Module.finrank ℝ (ApolarPieceThree lambda) +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) =
      Module.finrank ℝ (Form 3) at hquot
  change apolarHilbertValue lambda 3 3 +
      Module.finrank ℝ (leftApolarKernel lambda 3 3) =
      Module.finrank ℝ (Form 3) at hrank
  omega

theorem flatLefschetzMap_injective_iff_colon_eq
    (lambda : ApolarFunctional) (ell : Form 1) :
    Function.Injective (flatLefschetzMap lambda ell) ↔
      flatApolarColon23 lambda ell = leftApolarKernel lambda 2 4 := by
  constructor
  · intro hinj
    apply le_antisymm
    · intro f hf
      have hzero : flatLefschetzMap lambda ell
          (apolarPieceTwoMk lambda f) = 0 := by
        rw [flatLefschetzMap_mk]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hf
      have hmkzero : apolarPieceTwoMk lambda f = 0 :=
        hinj (by simpa using hzero)
      exact (Submodule.Quotient.mk_eq_zero _).mp hmkzero
    · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell
  · intro hcolon
    rw [← LinearMap.ker_eq_bot]
    rw [flatLefschetzMap, Submodule.ker_mapQ]
    change (flatApolarColon23 lambda ell).map
      (Submodule.mkQ (leftApolarKernel lambda 2 4)) = ⊥
    rw [hcolon]
    exact Submodule.mkQ_map_self _

theorem isFlatLefschetzForm_iff_colon_eq
    (lambda : ApolarFunctional) (ell : Form 1)
    (hflatHilbert : apolarHilbertValue lambda 2 4 =
      apolarHilbertValue lambda 3 3) :
    IsFlatLefschetzForm lambda ell ↔
      flatApolarColon23 lambda ell = leftApolarKernel lambda 2 4 := by
  have hdim : Module.finrank ℝ (ApolarPieceTwo lambda) =
      Module.finrank ℝ (ApolarPieceThree lambda) := by
    rw [finrank_apolarPieceTwo_eq_hilbert,
      finrank_apolarPieceThree_eq_hilbert, hflatHilbert]
  constructor
  · intro hbij
    exact (flatLefschetzMap_injective_iff_colon_eq lambda ell).mp hbij.1
  · intro hcolon
    have hinj : Function.Injective (flatLefschetzMap lambda ell) :=
      (flatLefschetzMap_injective_iff_colon_eq lambda ell).mpr hcolon
    have hsurj : Function.Surjective (flatLefschetzMap lambda ell) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    exact ⟨hinj, hsurj⟩

theorem isFlatLefschetzForm_of_colon_eq
    (lambda : ApolarFunctional) (ell : Form 1)
    (hflatHilbert : apolarHilbertValue lambda 2 4 =
      apolarHilbertValue lambda 3 3)
    (hcolon : flatApolarColon23 lambda ell =
      leftApolarKernel lambda 2 4) :
    IsFlatLefschetzForm lambda ell :=
  (isFlatLefschetzForm_iff_colon_eq lambda ell hflatHilbert).mpr hcolon

end TernarySextic
