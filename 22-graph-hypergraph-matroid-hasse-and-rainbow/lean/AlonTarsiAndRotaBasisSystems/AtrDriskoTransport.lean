import AlonTarsiAndRotaBasisSystems.AtrDriskoNetwork
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Basis assignments with a linear map on each edge

For a common unitriangular system the alternating sum is unchanged.
In a nonzero summand each local output index is bounded by its assigned
input index. Their global sums agree because each index occurs equally
often. The bounds therefore hold with equality edge by edge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ} {K : Type*} [Field K]

abbrev Square (m : ℕ) (K : Type*) := Matrix (Fin m) (Fin m) K
abbrev Edges (n m : ℕ) (K : Type*) := Fin n × Fin m → Square m K

def Unitriangular (A : Edges n m K) : Prop :=
  (∀ e i j, j < i → A e i j = 0) ∧ ∀ e i, A e i i = 1

/-- A column at edge `e` is transformed by its own matrix. -/
def receive (W : Ports n m) (A : Edges n m K) (B : Fin n → Square m K)
    (σ : Palette n m) (j : Fin n) : Square m K :=
  Matrix.of fun k l =>
    (A (j,l) * B (W (j,l)).1) k (σ (W (j,l)).1 (W (j,l)).2)

def collect (W : Ports n m) (A : Edges n m K) (ρ : Palette n m)
    (i : Fin n) : Square m K :=
  Matrix.of fun l k => A (W.symm (i,l)) (readColor W ρ i l) k

def parity (K : Type*) [Field K] (ρ : Palette n m) : K :=
  ∏ i, ((Equiv.Perm.sign (ρ i) : ℤ) : K)

def alternatingSum (W : Ports n m) (A : Edges n m K) (B : Fin n → Square m K) : K :=
  ∑ σ : Palette n m, parity K σ * ∏ j, (receive W A B σ j).det

theorem expand_rows (M : Fin n → Square m K) :
    (∏ j, (M j).det) = ∑ ρ : Palette n m, parity K ρ * ∏ j, ∏ l, M j (ρ j l) l := by
  simp_rw [Matrix.det_apply']
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]
  rfl

theorem expand_columns (M : Fin n → Square m K) :
    (∏ i, (M i).det) = ∑ σ : Palette n m, parity K σ * ∏ i, ∏ l, M i l (σ i l) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    expand_rows (fun i => (M i).transpose)

theorem transfer_product (W : Ports n m) (A : Edges n m K) (B : Fin n → Square m K)
    (σ ρ : Palette n m) :
    (∏ j, ∏ l, receive W A B σ j (ρ j l) l) =
      ∏ i, ∏ l, (collect W A ρ i * B i) l (σ i l) := by
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  refine Fintype.prod_equiv W _ _ ?_
  rintro ⟨j,l⟩
  simp only [receive, Matrix.of_apply, Matrix.mul_apply, collect, read_port,
    Prod.mk.eta, Equiv.symm_apply_apply]

theorem transfer (W : Ports n m) (A : Edges n m K) (B : Fin n → Square m K) :
    alternatingSum W A B =
      ∑ ρ : Palette n m, parity K ρ * ∏ i, (collect W A ρ i * B i).det := by
  unfold alternatingSum
  simp_rw [fun σ => expand_rows (receive W A B σ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [expand_columns, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [transfer_product, mul_left_comm]

theorem index_total (W : Ports n m) (ρ τ : Palette n m) :
    (∑ i, ∑ l, (readColor W ρ i l).val) = ∑ i, ∑ l, (τ i l).val := by
  rw [← Fintype.sum_prod_type']
  have hs (υ : Palette n m) :
      (∑ i, ∑ l, (υ i l).val) = ∑ _i : Fin n, ∑ l : Fin m, l.val :=
    Finset.sum_congr rfl (fun i _ => Equiv.sum_comp (υ i) Fin.val)
  rw [hs τ, ← hs ρ, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv W.symm _ _ (fun _ => rfl)

variable {A : Edges n m K} {W : Ports n m}

theorem input_bound (ha : Unitriangular A) (ρ : Palette n m) (i : Fin n)
    (h : (collect W A ρ i).det ≠ 0) :
    ∃ τ : Equiv.Perm (Fin m), ∀ l, (readColor W ρ i l).val ≤ (τ l).val := by
  rw [← Matrix.det_transpose, Matrix.det_apply'] at h
  obtain ⟨τ, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨τ, fun l => le_of_not_gt fun hl => ?_⟩
  exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) l (Finset.mem_univ _))
    (ha.1 _ _ _ hl)

theorem nonzero_good (ha : Unitriangular A) (ρ : Palette n m)
    (h : (∏ i, (collect W A ρ i).det) ≠ 0) : Good W ρ := by
  choose τ ht using fun i => input_bound ha ρ i
    (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _))
  have he (i : Fin n) :
      (∑ l, (readColor W ρ i l).val) = ∑ l, (τ i l).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun l _ => ht i l)).mp
      (index_total W ρ τ) i (Finset.mem_univ _)
  intro i
  have hf : readColor W ρ i = τ i := by
    funext l
    exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun k _ => ht i k)).mp
      (he i) l (Finset.mem_univ _))
  rw [hf]
  exact (τ i).bijective

theorem good_det (ha : Unitriangular A) {ρ : Palette n m} (h : Good W ρ) (i : Fin n) :
    (collect W A ρ i).det = (Atr.eps (readColor W ρ i) : K) := by
  let e := Equiv.ofBijective _ (h i)
  let D := (collect W A ρ i).submatrix e.symm id
  have he (k : Fin m) : readColor W ρ i (e.symm k) = k := e.apply_symm_apply k
  have hu : D.IsUpperTriangular := by
    intro k l hkl
    change A _ (readColor W ρ i (e.symm k)) l = 0
    rw [he]
    exact ha.1 _ _ _ hkl
  have hd (k : Fin m) : D k k = 1 := by
    change A _ (readColor W ρ i (e.symm k)) k = 1
    rw [he]
    exact ha.2 _ _
  have hh : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun k _ => hd k
  have hs : collect W A ρ i = D.submatrix (readColor W ρ i) id := by
    ext k l
    change _ = collect W A ρ i (e.symm (e k)) l
    rw [e.symm_apply_apply]
  rw [hs, Atr.row_minor, hh, mul_one]

theorem index_weight (ha : Unitriangular A) (W : Ports n m) (ρ : Palette n m) :
    parity K ρ * ∏ i, (collect W A ρ i).det = (signed W ρ : K) := by
  by_cases h : Good W ρ
  · simp_rw [good_det ha h]
    rw [signed, Int.cast_mul, Int.cast_prod, Int.cast_prod]
    rfl
  · have hz : (∏ i, (collect W A ρ i).det) = 0 := by
      by_contra hne
      exact h (nonzero_good ha ρ hne)
    rw [hz, mul_zero, signed_zero h, Int.cast_zero]

/-- Alternating determinant identity for edge-dependent unitriangular maps. -/
theorem transport (hs : Simple W) (ha : Unitriangular A) (B : Fin n → Square m K) :
    alternatingSum W A B =
      ((Equiv.Perm.sign W : ℤ) : K) * (coversSum m (neighbors W) : K) *
        ∏ i, (B i).det := by
  rw [transfer, ← Int.cast_mul, ← signed_sum hs, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp_rw [Matrix.det_mul]
  rw [Finset.prod_mul_distrib, ← mul_assoc, index_weight ha]

/-- Every input vector is used exactly once because `W` and each `σ i` are bijections. -/
theorem assignments (hs : Simple W) (ha : Unitriangular A)
    (ht : (coversSum m (neighbors W) : K) ≠ 0)
    (B : Fin n → Square m K) (hb : ∀ i, (B i).det ≠ 0) :
    ∃ σ : Palette n m, ∀ j, (receive W A B σ j).det ≠ 0 := by
  have hw : ((Equiv.Perm.sign W : ℤ) : K) ≠ 0 :=
    ((Equiv.Perm.sign W).isUnit.map (Int.castRingHom K)).ne_zero
  have hn : alternatingSum W A B ≠ 0 := by
    rw [transport hs ha]
    exact mul_ne_zero (mul_ne_zero hw ht) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨σ, fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j (Finset.mem_univ _)⟩

theorem Simple.col_degree (hs : Simple W) (i : Fin n) : (col (neighbors W) i).card = m := by
  rw [neighbors_transpose]
  exact hs.symm.degree _

/-- Degree one less than a prime works in characteristic zero and characteristic `p`. -/
theorem prime_count {p : ℕ} (hp : Nat.Prime p) (h : m + 1 = p)
    (hK : CharZero K ∨ CharP K p) (hs : Simple W) :
    (coversSum m (neighbors W) : K) ≠ 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  rcases hK with hc | hc
  · exact Int.cast_ne_zero.mpr (regular_nonzero hp h _ hs.degree hs.col_degree)
  · rw [Ne, CharP.intCast_eq_zero_iff K p, ← CharP.intCast_eq_zero_iff (ZMod p) p,
      regular_residue (h.trans (ZMod.card p).symm) _ hs.degree hs.col_degree]
    apply pow_ne_zero
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.dvd_factorial]
    exact Nat.not_le.mpr (h ▸ Nat.lt_succ_self m)

theorem prime_assignments {p : ℕ} (hp : Nat.Prime p) (h : m + 1 = p)
    (hK : CharZero K ∨ CharP K p) (hs : Simple W) (ha : Unitriangular A)
    (B : Fin n → Square m K) (hb : ∀ i, (B i).det ≠ 0) :
    ∃ σ : Palette n m, ∀ j, (receive W A B σ j).det ≠ 0 :=
  assignments hs ha (prime_count hp h hK hs) B hb

end

end Atr.Drisko
