import TernarySextic.TernarySexticProof.Catalecticant
import TernarySextic.TernarySexticProof.Certificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- A finite polynomial identity which turns a negative middle-catalecticant
square into an exact kernel direction for the factorization map. -/
def HasSyzygyCertificate
    (B : DotForm) (p : Poly) (u : RankFiveVec) (q : Poly) : Prop :=
  ∃ (iota : Type) (_ : Fintype iota),
    ∃ (alpha : iota → Fin 5 → ℝ) (n : iota → Poly) (beta : Fin 5 → ℝ),
      (∀ j, n j ∈ catalecticantKernel B p u) ∧
        (∑ j : iota, relationPoly u (alpha j) * n j) =
          relationPoly u beta * q ∧
        beta ≠ 0

def syzygyDirection {iota : Type*} [Fintype iota]
    (alpha : iota → Fin 5 → ℝ) (n : iota → Poly)
    (beta : Fin 5 → ℝ) (q : Poly) : RankFiveVec :=
  fun i ↦ (∑ j : iota, alpha j i • n j) - beta i • q

theorem syzygyDirection_admissible {iota : Type*} [Fintype iota]
    (alpha : iota → Fin 5 → ℝ) {n : iota → Poly}
    (beta : Fin 5 → ℝ) {q : Poly}
    (hn : ∀ j, IsCubic (n j)) (hq : IsCubic q) :
    IsAdmissibleDirection (syzygyDirection alpha n beta q) := by
  intro i
  unfold syzygyDirection IsCubic
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  refine max_le ?_ ?_
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro j _hj
    exact (MvPolynomial.totalDegree_smul_le (alpha j i) (n j)).trans (hn j)
  · exact (MvPolynomial.totalDegree_smul_le (beta i) q).trans hq

private theorem sum_mul_sum_comm {iota : Type*} [Fintype iota]
    (alpha : iota → Fin 5 → ℝ) (u : RankFiveVec) (n : iota → Poly) :
    (∑ i : Fin 5, ∑ j : iota, (alpha j i • u i) * n j) =
      ∑ j : iota, relationPoly u (alpha j) * n j := by
  classical
  calc
    (∑ i : Fin 5, ∑ j : iota, (alpha j i • u i) * n j) =
        ∑ j : iota, ∑ i : Fin 5, (alpha j i • u i) * n j := by
          rw [Finset.sum_comm]
    _ = ∑ j : iota, relationPoly u (alpha j) * n j := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [relationPoly, Finset.sum_mul]

theorem A_syzygyDirection {iota : Type*} [Fintype iota]
    (u : RankFiveVec) (alpha : iota → Fin 5 → ℝ) (n : iota → Poly)
    (beta : Fin 5 → ℝ) (q : Poly) :
    A u (syzygyDirection alpha n beta q) =
      (∑ j : iota, relationPoly u (alpha j) * n j) -
        relationPoly u beta * q := by
  classical
  unfold A syzygyDirection
  calc
    (∑ i : Fin 5, u i * ((∑ j : iota, alpha j i • n j) - beta i • q)) =
        (∑ i : Fin 5, ∑ j : iota, (alpha j i • u i) * n j) -
          ∑ i : Fin 5, (beta i • u i) * q := by
            simp [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (∑ j : iota, relationPoly u (alpha j) * n j) -
        relationPoly u beta * q := by
      rw [sum_mul_sum_comm, relationPoly, Finset.sum_mul]

theorem A_syzygyDirection_eq_zero {iota : Type*} [Fintype iota]
    {u : RankFiveVec} {alpha : iota → Fin 5 → ℝ} {n : iota → Poly}
    {beta : Fin 5 → ℝ} {q : Poly}
    (hsyzygy : (∑ j : iota, relationPoly u (alpha j) * n j) =
      relationPoly u beta * q) :
    A u (syzygyDirection alpha n beta q) = 0 := by
  rw [A_syzygyDirection, hsyzygy, sub_self]

private theorem kernel_linear_combo_mem {iota : Type*} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (alpha : iota → ℝ) {n : iota → Poly}
    (hnK : ∀ j, n j ∈ catalecticantKernel B p u) :
    (∑ j : iota, alpha j • n j) ∈ catalecticantKernel B p u := by
  exact Submodule.sum_mem _ fun j _hj ↦
    Submodule.smul_mem _ (alpha j) (hnK j)

private theorem dot_sigma_sum_left
    {B : DotForm} (v : RankFiveVec) (r : Poly) :
    B (sigma v) r = ∑ i : Fin 5, B ((v i) ^ 2) r := by
  classical
  unfold sigma
  refine Finset.induction_on (Finset.univ : Finset (Fin 5)) ?_ ?_
  · simp
  · intro i s hi ih
    calc
      B ((insert i s).sum fun i ↦ (v i) ^ 2) r =
          B ((v i) ^ 2 + s.sum fun i ↦ (v i) ^ 2) r := by simp [hi]
      _ = B ((v i) ^ 2) r + B (s.sum fun i ↦ (v i) ^ 2) r := by simp
      _ = B ((v i) ^ 2) r + s.sum (fun i ↦ B ((v i) ^ 2) r) := by rw [ih]
      _ = (insert i s).sum fun i ↦ B ((v i) ^ 2) r := by simp [hi]

private theorem dot_syzygyDirection_coord_sq
    {iota : Type*} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (alpha : iota → ℝ) {n : iota → Poly} (beta : ℝ) {q : Poly}
    (hnK : ∀ j, n j ∈ catalecticantKernel B p u)
    (hq : IsCubic q) :
    B (((∑ j : iota, alpha j • n j) - beta • q) ^ 2) (residual p u) =
      beta ^ 2 * B (q ^ 2) (residual p u) := by
  let N : Poly := ∑ j : iota, alpha j • n j
  have hNK : N ∈ catalecticantKernel B p u :=
    kernel_linear_combo_mem alpha hnK
  have hN_N : B (N * N) (residual p u) = 0 := hNK.2 N hNK.1
  have hN_q : B (N * q) (residual p u) = 0 := hNK.2 q hq
  have hq_N : B (q * N) (residual p u) = 0 := by
    rw [mul_comm]
    exact hN_q
  have hsquare :
      (N - beta • q) ^ 2 =
        N * N - N * (beta • q) - (beta • q) * N +
          (beta ^ 2) • (q ^ 2) := by
    rw [pow_two]
    simp [MvPolynomial.smul_eq_C_mul]
    ring
  calc
    B (((∑ j : iota, alpha j • n j) - beta • q) ^ 2) (residual p u) =
        B ((N - beta • q) ^ 2) (residual p u) := by rfl
    _ = B (N * N - N * (beta • q) - (beta • q) * N +
          (beta ^ 2) • (q ^ 2)) (residual p u) := by rw [hsquare]
    _ = beta ^ 2 * B (q ^ 2) (residual p u) := by
      simp [sub_eq_add_neg, hN_N, hN_q, hq_N]

theorem dot_sigma_syzygyDirection
    {iota : Type*} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (alpha : iota → Fin 5 → ℝ) {n : iota → Poly}
    (beta : Fin 5 → ℝ) {q : Poly}
    (hnK : ∀ j, n j ∈ catalecticantKernel B p u)
    (hq : IsCubic q) :
    B (sigma (syzygyDirection alpha n beta q)) (residual p u) =
      (∑ i : Fin 5, (beta i) ^ 2) * B (q ^ 2) (residual p u) := by
  classical
  rw [dot_sigma_sum_left]
  calc
    (∑ i : Fin 5,
        B ((syzygyDirection alpha n beta q i) ^ 2) (residual p u)) =
        ∑ i : Fin 5, (beta i) ^ 2 * B (q ^ 2) (residual p u) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      exact dot_syzygyDirection_coord_sq
        (fun j ↦ alpha j i) (beta i) hnK hq
    _ = (∑ i : Fin 5, (beta i) ^ 2) * B (q ^ 2) (residual p u) := by
      rw [Finset.sum_mul]

theorem false_of_syzygy_negative_curvature
    {iota : Type*} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {alpha : iota → Fin 5 → ℝ} {n : iota → Poly}
    {beta : Fin 5 → ℝ} {q : Poly}
    (hsocp : IsSOCP B p u)
    (hnK : ∀ j, n j ∈ catalecticantKernel B p u)
    (hq : IsCubic q)
    (hsyzygy : (∑ j : iota, relationPoly u (alpha j) * n j) =
      relationPoly u beta * q)
    (hbeta : beta ≠ 0)
    (hnegq : B (q ^ 2) (residual p u) < 0) : False := by
  let v : RankFiveVec := syzygyDirection alpha n beta q
  have hnCubic : ∀ j, IsCubic (n j) := fun j ↦ (hnK j).1
  have hvadm : IsAdmissibleDirection v :=
    syzygyDirection_admissible alpha beta hnCubic hq
  have hA : A u v = 0 := A_syzygyDirection_eq_zero hsyzygy
  have hsum_pos : 0 < ∑ i : Fin 5, (beta i) ^ 2 :=
    sum_sq_pos_of_ne_zero beta hbeta
  have hsigma := dot_sigma_syzygyDirection alpha beta hnK hq
  have hneg_sigma : B (sigma v) (residual p u) < 0 := by
    rw [hsigma]
    nlinarith
  exact false_of_negative_curvature_direction hsocp hvadm hA hneg_sigma

theorem hasSyzygyCertificate_of_product_identity
    {iota : Type} [Fintype iota]
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {m : iota → Poly} {n : iota → Poly} {s q : Poly}
    (hmL : ∀ j, m j ∈ spanU u)
    (hnK : ∀ j, n j ∈ catalecticantKernel B p u)
    (hsL : s ∈ spanU u)
    (hsne : s ≠ 0)
    (hprod : (∑ j : iota, m j * n j) = s * q) :
    HasSyzygyCertificate B p u q := by
  classical
  have hmCoeff : ∀ j, ∃ c : Fin 5 → ℝ, relationPoly u c = m j := by
    intro j
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hmL j) with
      ⟨c, hc⟩
    exact ⟨c, by simpa [spanU, relationPoly] using hc⟩
  choose alpha halpha using hmCoeff
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hsL with
    ⟨beta, hbeta⟩
  have hbetaEq : relationPoly u beta = s := by
    simpa [spanU, relationPoly] using hbeta
  have hbetaNe : beta ≠ 0 := by
    intro hz
    apply hsne
    rw [← hbetaEq, hz]
    simp [relationPoly]
  refine ⟨iota, inferInstance, alpha, n, beta, hnK, ?_, hbetaNe⟩
  calc
    (∑ j : iota, relationPoly u (alpha j) * n j) =
        ∑ j : iota, m j * n j := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [halpha j]
    _ = s * q := hprod
    _ = relationPoly u beta * q := by rw [hbetaEq]

theorem HasSyzygyCertificate.add_catalecticantKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec} {q k : Poly}
    (hq : HasSyzygyCertificate B p u q)
    (hk : k ∈ catalecticantKernel B p u) :
    HasSyzygyCertificate B p u (q + k) := by
  classical
  rcases hq with ⟨iota, hiota, alpha, n, beta, hnK, hid, hbeta⟩
  letI : Fintype iota := hiota
  let alpha' : Sum iota Unit → Fin 5 → ℝ := fun
    | Sum.inl j => alpha j
    | Sum.inr _ => beta
  let n' : Sum iota Unit → Poly := fun
    | Sum.inl j => n j
    | Sum.inr _ => k
  refine ⟨Sum iota Unit, inferInstance, alpha', n', beta, ?_, ?_, hbeta⟩
  · intro j
    cases j with
    | inl j => exact hnK j
    | inr j => exact hk
  · rw [Fintype.sum_sum_type]
    simp only [alpha', n', Finset.univ_unique, Finset.sum_singleton]
    rw [hid]
    ring

theorem HasSyzygyCertificate.of_sub_mem_catalecticantKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec} {q qZero : Poly}
    (hqZero : HasSyzygyCertificate B p u qZero)
    (hk : q - qZero ∈ catalecticantKernel B p u) :
    HasSyzygyCertificate B p u q := by
  have hcert := hqZero.add_catalecticantKernel hk
  simpa [sub_add_cancel] using hcert

theorem residual_eq_zero_of_syzygy_certificates_for_negative_squares
    {B : DotForm} [Fact B.toQuadraticMap.PosDef]
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (hcert : ∀ q : Poly, IsCubic q →
      B (q ^ 2) (residual p u) < 0 →
      HasSyzygyCertificate B p u q) :
    residual p u = 0 := by
  by_contra hres
  rcases exists_negative_sos_summand_of_nonzero_residual
      (B := B) hu hp hsocp.1 hres with ⟨q, hq, hnegq⟩
  rcases hcert q hq hnegq with
    ⟨iota, hiota, alpha, n, beta, hnK, hsyzygy, hbeta⟩
  letI : Fintype iota := hiota
  exact false_of_syzygy_negative_curvature
    (B := B) (p := p) (u := u) (alpha := alpha) (n := n)
    (beta := beta) (q := q) hsocp hnK hq hsyzygy hbeta hnegq

end TernarySextic
