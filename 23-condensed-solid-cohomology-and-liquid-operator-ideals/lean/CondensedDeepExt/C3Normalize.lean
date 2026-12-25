import CondensedDeepExt.C3Flag
import CondensedDeepExt.C3Change

noncomputable section
open Finset CondensedDeep.Grass CondensedDeep.Newton
open CondensedDeepExt.C3Flag CondensedDeepExt.C3Change
namespace CondensedDeepExt.C3Normalize

def b (n : ℕ) := n*(n-1)/2

lemma b_succ (n : ℕ) : b (n+1) = b n + n := by
  unfold b
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

lemma b_add (n m : ℕ) : b (n+m) = b n + b m + n*m := by
  induction m with
  | zero => simp [b]
  | succ m ih =>
    rw [← Nat.add_assoc, b_succ, ih, b_succ]
    ring

variable {q l k j t : ℕ}

lemma low_index (ht : t ≤ l) (hk : k ≤ t) :
    b (l-k) + k*(l-t) = b l - b t + b (t-k) := by
  have e : k*(l-k) = k*(l-t)+k*(t-k) := by
    rw [← mul_add, show l-t+(t-k) = l-k by omega]
  have h₁ := b_add k (l-k)
  have h₂ := b_add k (t-k)
  have h₃ := b_add t (l-t)
  rw [Nat.add_sub_of_le (hk.trans ht)] at h₁
  rw [Nat.add_sub_of_le hk] at h₂
  rw [Nat.add_sub_of_le ht] at h₃
  omega

lemma high_index (ht : t ≤ l) (hj : j ≤ 36) (hk : 2*l ≤ j+t) :
    b (j-l) + (72-j)*(l-t) = b l - b t + (b (j+t-2*l) + (l-t)*(72-2*l)) := by
  have h₁ := b_add (j+t-2*l) (l-t)
  rw [show j+t-2*l+(l-t) = j-l by omega] at h₁
  have h₂ := b_add t (l-t)
  rw [Nat.add_sub_of_le ht] at h₂
  have h₃ : (j+t-2*l)*(l-t) + (72-j)*(l-t) = t*(l-t) + (l-t)*(72-2*l) := by
    rw [mul_comm (l-t) (72-2*l), ← add_mul, ← add_mul, show j+t-2*l+(72-j) = t+(72-2*l) by omega]
  omega

def d (q : ℕ) (P : ℕ → ℕ → ℝ) (l k : ℕ) := (q:ℝ)^30 * (q:ℝ)⁻¹^(b (l-k)) * P l k

def c (q : ℕ) (P : ℕ → ℕ → ℝ) (l t : ℕ) :=
  (if l = 36 ∧ t = 36 then (1:ℝ) else 0) +
    (∑ k ∈ range l, d q P l k * flag q l k t) -
      ∑ j ∈ Ioc l 36, d q P j l * (flag q 72 (2*l-t) j / flag q 72 l j)

theorem transfers (q : ℕ) (P : ℕ → ℕ → ℝ) : Transfers q 36 (c q P) (d q P) := by
  intro l _ t _
  unfold c
  rw [show 2*36 = (72 : ℕ) by decide]
  ring

lemma collect {a u v e : ℕ} (hq : 11 ≤ q) (he : u+v = a+e)
    {y z f g h : ℝ} (hf : y*f = (q:ℝ)⁻¹^v * g * h) (p : ℝ) :
    (q:ℝ)^a * (q:ℝ)⁻¹^30 * (y*z) * (((q:ℝ)^30 * (q:ℝ)⁻¹^u * p)*f) =
      (q:ℝ)⁻¹^e * p * g * h * z := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h₀ : (q:ℝ)⁻¹^30 * (q:ℝ)^30 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hp.ne',one_pow]
  have h₁ : (q:ℝ)^a * (q:ℝ)⁻¹^u * (q:ℝ)⁻¹^v = (q:ℝ)⁻¹^e := by
    rw [mul_assoc, ← pow_add, he, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne',
      one_pow,one_mul]
  calc
    _ = ((q:ℝ)⁻¹^30 * (q:ℝ)^30) * ((q:ℝ)^a * (q:ℝ)⁻¹^u * (y*f) * z * p) := by ring
    _ = ((q:ℝ)^a * (q:ℝ)⁻¹^u * (q:ℝ)⁻¹^v) * p * g * h * z := by rw [h₀,hf]; ring
    _ = _ := by rw [h₁]

lemma incoming (hq : 11 ≤ q) (hl : l ≤ 36) (ht : t ≤ l) (hk : k < l)
    (P : ℕ → ℕ → ℝ) : let x := (q:ℝ)⁻¹
    (q:ℝ)^(b l - b t) * x^30 * (phi x l * phi x (72-l)) * (d q P l k * flag q l k t) =
      if k ≤ t then x^(b (t-k)) * P l k * block x t k * phi x (l-k) * phi x (72-l) else 0 := by
  dsimp only
  have he := low hq hl ht hk
  by_cases h : k ≤ t
  · rw [ite_eq_left h] at he ⊢
    exact collect hq (low_index ht h) he _
  · rw [ite_eq_right h] at he ⊢
    rw [(mul_eq_zero.mp he).resolve_left (phi_pos hq l).ne',mul_zero,mul_zero]

lemma outgoing (hq : 11 ≤ q) (hl : l ≤ 36) (ht : t ≤ l)
    (hj : l < j) (hu : j ≤ 36) (P : ℕ → ℕ → ℝ) : let x := (q:ℝ)⁻¹
    (q:ℝ)^(b l - b t) * x^30 * (phi x l * phi x (72-l)) *
       (d q P j l * (flag q 72 (2*l-t) j / flag q 72 l j)) =
      if 2*l ≤ j+t then x^(b (j+t-2*l)+(l-t)*(72-2*l)) * P j l *
        block x (72-2*l+t) (72-j) * phi x (j-l) * phi x l else 0 := by
  dsimp only
  have he := high hq hl ht hj hu
  by_cases h : 2*l ≤ j+t
  · rw [ite_eq_left h] at he ⊢
    rw [mul_comm (phi _ l)]
    exact collect hq (high_index ht hu h) he _
  · rw [ite_eq_right h] at he ⊢
    rw [(mul_eq_zero.mp he).resolve_left (phi_pos hq (72-l)).ne',mul_zero,mul_zero]

theorem normalized (hq : 11 ≤ q) (hl : l ≤ 36) (ht : t ≤ l)
    (P : ℕ → ℕ → ℝ) : let x := (q:ℝ)⁻¹
    (q:ℝ)^(b l - b t) * x^30 * (phi x l * phi x (72-l)) * c q P l t =
      (if l=36 ∧ t=36 then x^30 * phi x l * phi x (72-l) else 0) +
        (∑ k ∈ range l, if k≤t then
          x^(b (t-k)) * P l k * block x t k * phi x (l-k) * phi x (72-l) else 0) -
        ∑ j ∈ Ioc l 36, if 2*l ≤ j+t then x^(b (j+t-2*l)+(l-t)*(72-2*l)) *
          P j l * block x (72-2*l+t) (72-j) * phi x (j-l) * phi x l else 0 := by
  dsimp only
  unfold c
  rw [mul_sub,mul_add,mul_sum,mul_sum]
  congr 1
  · congr 1
    · by_cases h : l = 36 ∧ t = 36
      · obtain ⟨rfl,rfl⟩ := h
        simp [mul_assoc]
      · simp [h]
    · exact sum_congr rfl fun _ hk => incoming hq hl ht (mem_range.mp hk) P
  · exact sum_congr rfl fun _ hj => outgoing hq hl ht (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2 P

end CondensedDeepExt.C3Normalize
