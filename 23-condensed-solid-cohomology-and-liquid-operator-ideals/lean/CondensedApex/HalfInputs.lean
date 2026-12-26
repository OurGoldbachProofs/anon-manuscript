import CondensedApex.HalfProjection

/-! Sharp input prices for weighted Hadamard compositions. The comparison
quantifies over arbitrary countable coordinate decompositions. -/

noncomputable section
namespace CondensedApex.Half
open CondensedAnalytic.OperatorIdeals.Lower
open Finset

variable {n : ℕ} {v : Vec n} {w a : ℕ → ℝ} {X Y : ℕ → Vec n} {H : Rows n n}

lemma length (x : Vec n) : len x ≤ ∑ i, |x i| := by
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => |x i|)
    fun i _ => abs_nonneg _
  simp only [sq_abs] at h
  exact (Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun _ _ => abs_nonneg _),h⟩)

theorem input_price (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * basis i j))
    (hb : ∀ k, (∑ j, |X k j|) * (∑ i, |Y k i|) ≤ w k ^ 2) :
    ∑ i, v i ≤ ∑' k, w k :=
  diagonal hv hw hs he fun k =>
    (mul_le_mul (length _) (length _) (len_nn _) (by positivity)).trans (hb k)

def read (H : Rows n n) (x : Vec n) : Vec n :=
  fun j => (∑ i, H i j * x i) / n

lemma energy (h : ∀ i j, ∑ b, H i b * H j b = (n:ℝ) * basis i j)
    (x : Vec n) :
    ∑ b, (∑ i, H i b * x i)^2 = (n:ℝ) * ∑ i, x i ^ 2 := by
  calc
    _ = ∑ b, ∑ i, ∑ j, H i b * H j b * (x i * x j) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sq,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [← sum_mul,h]
      simp [basis,sq,mul_ite,ite_mul]

lemma read_bound (hn : 0 < n) (h : ∀ i j, ∑ b, H i b * H j b = (n:ℝ) * basis i j)
    {x : Vec n} {s : ℝ} (hs : 0 ≤ s) (hx : ∀ i, |x i| ≤ s) :
    len (read H x) ≤ s := by
  rw [len,Real.sqrt_le_iff]
  refine ⟨hs,?_⟩
  simp only [read,div_pow,← sum_div,energy h]
  have ht : ∑ i, x i^2 ≤ (n:ℝ) * s^2 := by
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ n)).trans_eq (by ring)

lemma read_series (hn : 0 < n) (hh : ∀ i j, ∑ b, H b i * H b j = (n:ℝ) * basis i j)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * H j i)) (i j : Fin n) :
    HasSum (fun k => read H (X k) j * Y k i) (v i ^ 2 * basis i j) := by
  have h : HasSum (fun k => ∑ b, (X k b * Y k i) * H b j)
      (∑ b, (v i ^ 2 * H b i) * H b j) :=
    hasSum_sum fun b _ => (he i b).mul_right (H b j)
  have ht : ∑ b, v i ^ 2 * H b i * H b j = v i ^ 2 * ((n:ℝ) * basis i j) := by
    simp_rw [mul_assoc,← mul_sum,hh]
  rw [ht] at h
  have h₁ := h.div_const (n:ℝ)
  have h₂ : v i ^ 2 * ((n:ℝ) * basis i j) / n = v i ^ 2 * basis i j := by
    field_simp
  rw [h₂] at h₁
  convert h₁ using 1
  ext k
  simp only [read,div_mul_eq_mul_div,sum_mul]
  exact congrArg (fun z : ℝ => z / n) (sum_congr rfl (fun b _ => by ring))

theorem hadamard_price (hn : 0 < n)
    (hr : ∀ i j, ∑ b, H i b * H j b = (n:ℝ) * basis i j)
    (hc : ∀ i j, ∑ b, H b i * H b j = (n:ℝ) * basis i j)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (he : ∀ i j, HasSum (fun k => X k j * Y k i) (v i ^ 2 * H j i))
    (ha : ∀ k, 0 ≤ a k) (hx : ∀ k j, |X k j| ≤ a k)
    (hb : ∀ k, a k * (∑ i, |Y k i|) ≤ w k ^ 2) :
    ∑ i, v i ≤ ∑' k, w k :=
  diagonal hv hw hs (X := fun k => read H (X k)) (Y := Y) (read_series hn hc he)
    fun k => (mul_le_mul (read_bound hn hr (ha k) (hx k)) (length _) (len_nn _)
      (ha k)).trans (hb k)

end CondensedApex.Half
