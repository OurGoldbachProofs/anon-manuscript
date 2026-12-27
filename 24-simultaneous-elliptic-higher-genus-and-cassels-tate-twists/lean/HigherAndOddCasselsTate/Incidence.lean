import HigherAndOddCasselsTate.Sieve
import HigherAndOddCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Window
open Finset Real LinearMap Module
variable {I : Type} [Fintype I]

/-- A failed even-dimensional alternating test over the field of three
elements costs at least eight nonzero rows, not just one. -/
theorem eight {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [FiniteDimensional (ZMod 3) V] (B : LinearMap.BilinForm (ZMod 3) V)
    (alt : Alt B) (t : ℕ) (even : finrank (ZMod 3) V = 2*t)
    (fail : ¬ Function.Injective B) : 9 ≤ Nat.card (ker B) := by
  obtain ⟨s,hs⟩ := even_rank alt
  unfold rk at hs
  have r := B.finrank_range_add_finrank_ker
  have h : finrank (ZMod 3) (ker B) ≠ 0 :=
    fun e => fail (ker_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3),Nat.card_zmod]
  exact le_trans (by decide : 9 ≤ 3^2) (Nat.pow_le_pow_right (by decide) (by omega))

theorem incidence (S T : Finset ℕ) (B : I → Finset ℕ)
    (w : ℕ → ℝ) (L X δ E : ℝ) (pos : ∀ q, 0 ≤ w q) (hl : 0 < L)
    (hd : 0 < δ) (he : 0 ≤ E) (small : 20*E ≤ X)
    (wt : ∀ q ∈ T, w q ≤ L) (sub : ∀ i, B i ⊆ S)
    (eightfold : ∀ q ∈ S, q ∉ T → 8 ≤ ∑ i, if q ∈ B i then (1:ℝ) else 0)
    (lo : δ * (X-2*E) ≤ ∑ q ∈ S, w q)
    (hi : ∀ i, ((Fintype.card I:ℝ)+1) * (∑ q ∈ B i, w q) ≤ 3*δ*(X+2*E)) :
    δ * X / (4 * L) ≤ (T.card : ℝ) := by
  classical
  have upper : (∑ i, ∑ q ∈ B i, w q) ≤ 3*δ*(X+2*E) := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I:ℝ)+1 by positivity)
    rw [mul_sum,add_mul,one_mul]
    have s := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_const,card_univ,nsmul_eq_mul] at s
    exact s.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  have rows : (∑ q ∈ S, ∑ i, if q ∈ B i then w q else 0) = ∑ i, ∑ q ∈ B i, w q := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i)]
  have point (q : ℕ) (hq : q ∈ S) : 8 * w q ≤
      (if q ∈ T then 8 * L else 0) + ∑ i, if q ∈ B i then w q else 0 := by
    by_cases ok : q ∈ T
    · rw [ite_eq_left ok]
      exact (mul_le_mul_of_nonneg_left (wt q ok) (by norm_num : (0:ℝ) ≤ 8)).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> simp [pos]))
    rw [ite_eq_right ok,zero_add]
    simpa only [sum_mul,ite_mul,one_mul,zero_mul] using
      (mul_le_mul_of_nonneg_right (eightfold q hq ok) (pos q))
  have bound := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,rows,← sum_filter,sum_const,nsmul_eq_mul] at bound
  have sz : (({q ∈ S | q ∈ T}).card : ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [lo,upper,bound,mul_le_mul_of_nonneg_right sz hl.le,
    mul_le_mul_of_nonneg_left small hd.le,mul_nonneg hd.le he]

theorem alternating_count (N n X : ℕ) (C : ℕ → Prop) (T : ℕ → Prop)
    (B : I → ℕ → Prop) (δ : ℝ) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : (2000 * (n:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ))
    (start : Endpoints N n X δ C)
    (sub : ∀ i q, B i q → C q)
    (overlap : ∀ q ∈ interval N C X, ¬ T q →
      8 ≤ ∑ i, if q ∈ interval N (B i) X then (1:ℝ) else 0)
    (test : ∀ i, ∃ d, 0 < d ∧ ((Fintype.card I:ℝ)+1)*d ≤ 3*δ ∧ Endpoints N n X d (B i)) :
    δ * X / (4 * log (2*X:ℝ)) ≤ ((interval N (fun q => C q ∧ T q) X).card:ℝ) := by
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < log (2*X:ℝ) := log_pos (by linarith)
  let E := 100 * (n:ℝ) * √(X:ℝ) * height N X ^ 2
  have he : 0 ≤ E := by unfold E; positivity
  have small : 20*E ≤ (X:ℝ) := by
    have b := budget X (2*n) (height N X) (by positivity) (by
      convert large using 1; ring)
    unfold E
    linarith
  apply incidence (interval N C X) _ (fun i => interval N (B i) X)
    (fun q => log (q:ℝ)) _ _ _ E _ hl hd he small
  · intro q hq
    obtain ⟨_,h,p,_⟩ := (member _ _ _ _).mp hq
    exact log_le_log (by exact_mod_cast p.pos) (by exact_mod_cast h)
  · intro i q hq
    obtain ⟨a,b,c,e,h⟩ := (member _ _ _ _).mp hq
    exact (member _ _ _ _).mpr ⟨a,b,c,e,sub _ _ h⟩
  · intro q hq h
    obtain ⟨a,b,c,e,f⟩ := (member _ _ _ _).mp hq
    exact overlap _ hq fun t => h ((member _ _ _ _).mpr ⟨a,b,c,e,f,t⟩)
  · have z := (abs_le.mp (mass _ _ _ _ _ start)).1
    rw [mul_comm]
    apply (le_div_iff₀ hd).mp
    unfold E
    linarith
  · intro i
    obtain ⟨d,dp,m,e⟩ := test i
    have u := (abs_le.mp (mass _ _ _ _ _ e)).2
    have a : ∑ q ∈ interval N (B i) X, log (q:ℝ) ≤ (X+2*E)*d := by
      apply (div_le_iff₀ dp).mp
      unfold E
      linarith
    apply (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ Fintype.card I+1)).trans
    rw [mul_comm _ d,← mul_assoc]
    exact mul_le_mul_of_nonneg_right m (by positivity)
  · intro q
    by_cases h : q = 0
    · simp [h]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))

end Window

end HigherAndOddCasselsTate
