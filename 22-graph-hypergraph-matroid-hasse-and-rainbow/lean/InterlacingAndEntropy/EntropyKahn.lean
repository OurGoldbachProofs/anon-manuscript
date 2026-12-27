module
public import InterlacingAndEntropy.EntropyCover

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] (P : Law Ω)

/-- Neighborhood weight, with both binary choices available only at the empty pattern. -/
def weight (d : ℕ) (z : I → Bool) : ℝ :=
  if z = (fun _ => false) then 2 ^ d else 1

theorem weight_pos (d : ℕ) (z : I → Bool) : 0 < weight d z := by
  unfold weight
  split <;> positivity

theorem normalizer (d : ℕ) (h : Fintype.card I = d) :
    ∑ z : I → Bool, weight d z = 2 ^ (d + 1) - 1 := by
  have hw (z : I → Bool) : weight d z =
      1 + if z = (fun _ => false) then (2 : ℝ) ^ d - 1 else 0 := by
    unfold weight
    split <;> ring
  simp [hw, sum_add_distrib, h]
  ring

theorem two_power (d : ℕ) : 1 < (2 : ℝ) ^ (d + 1) :=
  one_lt_pow₀ (by norm_num) (by simp)

theorem neighborhood (X : Ω → I → Bool) (Y : Ω → Bool)
    (d : ℕ) (hd : Fintype.card I = d)
    (hind : ∀ w, Y w = true → X w = (fun _ => false)) :
    H P X + d * cond P Y X ≤ log (2 ^ (d + 1) - 1) := by
  let Z : ℝ := 2 ^ (d + 1) - 1
  have hz : 0 < Z := sub_pos.mpr (two_power d)
  have hg := (gibbs P X (fun z => weight d z / Z)
    (fun w => div_pos (weight_pos _ _) hz) (by
      apply (sum_le_univ_sum_of_nonneg (fun z => (div_pos (weight_pos d z) hz).le)).trans
      simp only [div_eq_mul_inv, ← sum_mul, normalizer d hd]
      exact (mul_inv_cancel₀ hz.ne').le)).1
  let T (x : I → Bool) : Finset Bool := if x = (fun _ => false) then univ else {false}
  have ht (w : Ω) : Y w ∈ T (X w) := by
    cases h : Y w
    · unfold T
      split <;> simp
    · simp [T, hind w h]
  have hb := cond_support P X Y T ht
  refine (add_le_add hg (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d))).trans ?_
  change _ ≤ log Z
  have hZ : log Z = ∑ i, P.prob i * log Z := by rw [← sum_mul, P.total, one_mul]
  rw [mul_sum, ← sum_add_distrib, hZ]
  apply sum_le_sum
  intro w _
  change P.prob w * -log (weight d (X w) / Z) + _ ≤ P.prob w * log Z
  rw [log_div (weight_pos _ _).ne' hz.ne']
  by_cases h : X w = (fun _ => false)
  · simp only [weight, T, ite_eq_left h, card_univ, Fintype.card_bool, Nat.cast_ofNat, log_pow]
    exact le_of_eq (by ring)
  · simp only [weight, T, ite_eq_right h, card_singleton, Nat.cast_one, log_one]
    exact le_of_eq (by ring)

theorem kahn_entropy (N : J → Finset I) (d : ℕ)
    (hl : ∀ i, d ≤ #{j | i ∈ N j}) (hr : ∀ j, #(N j) = d)
    (X : Ω → I → Bool) (Y : Ω → J → Bool)
    (hind : ∀ w j, Y w j = true → ∀ i ∈ N j, X w i = false) :
    d * H P (pair X Y) ≤ Fintype.card J * log (2 ^ (d + 1) - 1) := by
  rw [chain, mul_add]
  have h := cond_subadditive P Y X
  refine (add_le_add (shearer P X N d hl) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d))).trans ?_
  rw [mul_sum, ← sum_add_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (conditioning P X (fun w => Y w j) (proj (N j) X) ?_) (Nat.cast_nonneg d))).trans
    (neighborhood P _ _ d ((Fintype.card_coe _).trans (hr j)) ?_)
  · exact fun _ _ he => funext fun i => congrFun he i
  · exact fun w hw => funext fun i => hind w j hw i i.prop

def independent (N : J → Finset I) : Finset ((I → Bool) × (J → Bool)) :=
  univ.filter fun w => ∀ j, w.2 j = true → ∀ i ∈ N j, w.1 i = false

theorem kahn_power (N : J → Finset I) (d : ℕ)
    (hl : ∀ i, d ≤ #{j | i ∈ N j}) (hr : ∀ j, #(N j) = d) :
    #(independent N) ^ d ≤ (2 ^ (d + 1) - 1) ^ Fintype.card J := by
  have hs : (independent N).Nonempty := ⟨(fun _ => false, fun _ => false), by simp [independent]⟩
  have : Nonempty (independent N) := hs.to_subtype
  have hp : 0 < (#(independent N) : ℝ) := by exact_mod_cast card_pos.mpr hs
  let X := fun w : independent N => w.val.1
  let Y := fun w : independent N => w.val.2
  have h := kahn_entropy (uniform (independent N)) N d hl hr X Y
    (fun w => (mem_filter.mp w.prop).2)
  have hi : Function.Injective (pair X Y) := fun _ _ h => Subtype.ext h
  rw [H_uniform hi, Fintype.card_coe, ← log_pow, ← log_pow] at h
  have hn := (log_le_log_iff (pow_pos hp d)
    (pow_pos (sub_pos.mpr (two_power d)) (Fintype.card J))).mp h
  have ht : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
  exact_mod_cast (show ((#(independent N) ^ d : ℕ) : ℝ) ≤
    (((2 ^ (d + 1) - 1) ^ Fintype.card J : ℕ) : ℝ) by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ht, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact hn)

theorem regular_size (N : J → Finset I) {d : ℕ} (hd : 0 < d)
    (hl : ∀ i, #{j | i ∈ N j} = d) (hr : ∀ j, #(N j) = d) :
    Fintype.card I = Fintype.card J := by
  apply Nat.eq_of_mul_eq_mul_right hd
  calc
    _ = ∑ i : I, ∑ j : J, if i ∈ N j then 1 else 0 := by
      simp [hl]
    _ = _ := by
      rw [sum_comm]
      simp [hr]

theorem kahn (N : J → Finset I) {d : ℕ} (hd : 0 < d)
    (hl : ∀ i, #{j | i ∈ N j} = d) (hr : ∀ j, #(N j) = d) :
    #(independent N) ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ (Fintype.card I + Fintype.card J) := by
  rw [regular_size N hd hl hr, pow_add, two_mul, pow_add]
  have h := kahn_power N d (fun i => (hl i).ge) hr
  exact Nat.mul_le_mul h h

theorem kahn_zero (N : J → Finset I) (h : ∀ j, #(N j) = 0) :
    #(independent N) = 2 ^ (Fintype.card I + Fintype.card J) := by
  have he : ∀ j, N j = ∅ := fun j => card_eq_zero.mp (h j)
  simp [independent, he, pow_add]

end InterlacingAndEntropy.Entropy
