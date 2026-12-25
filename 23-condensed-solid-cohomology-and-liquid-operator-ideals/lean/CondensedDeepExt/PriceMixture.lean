import CondensedAnalytic.LiquidTheory.StripScalar

namespace CondensedDeepExt.Mixture

open CondensedAnalytic.LiquidTheory.Price Finset

set_option maxRecDepth 8192

abbrev Table := ℕ → ℕ → ℤ

/-- Walsh signs on the first sixteen inputs, indexing from zero. -/
def walsh (i j : ℕ) : ℤ :=
  let t := i &&& j
  if (t+(t >>> 1)+(t >>> 2)+(t >>> 3))%2 = 0 then 1 else -1

def countAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && countAll f n

def total {A : Type} [AddMonoid A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => total f n + f n

lemma all_spec {f : ℕ → Bool} {n i : ℕ} (h : countAll f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [countAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h.1
    exact ih h.2 hl

lemma total_eq_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def weighted (n : ℕ) (A : Table) (k : ℕ) :=
  total (fun i => (n-i)^2 * (A k i).natAbs) n

def correct (n : ℕ) (H Y X : Table) :=
  countAll (fun i => countAll (fun j =>
    total (fun k => Y k i * X k j) n == H i j) n) n

def cheap (n : ℕ) (Y X : Table) (u : ℕ → ℕ) :=
  countAll (fun k => decide (weighted n Y k * weighted n X k * 10000^3 ≤ u k ^ 3)) n &&
    decide (1000 * (total u n)^3 < 1028 * 10000^3 * (total (fun i => n-i) n)^4)

noncomputable section

def embed (n : ℕ) (A : Table) (k i : ℕ) : ℝ := ((n-i:ℕ):ℝ)^2 * A k i

def cost (n : ℕ) (Y X : ℕ → ℕ → ℝ) :=
  ∑ k ∈ range n, root ((∑ i ∈ range n, |Y k i|) * (∑ j ∈ range n, |X k j|))

/-- The coordinate representation fixes the two input prices in this finite comparison. -/
def Certificate (n : ℕ) (H : Table) : Prop :=
  ∃ Y X : ℕ → ℕ → ℝ, (∀ i < n, ∀ j < n, (∑ k ∈ range n, Y k i * X k j) =
      ((n-i:ℕ):ℝ)^2 * ((n-j:ℕ):ℝ)^2 * H i j) ∧
    cost n Y X ^ 3 < (1028/1000) * (∑ i ∈ range n, ((n-i:ℕ):ℝ))^4

lemma embed_mass (n : ℕ) (A : Table) (k : ℕ) :
    (∑ i ∈ range n, |embed n A k i|) = (weighted n A k : ℝ) := by
  rw [weighted,total_eq_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [embed,abs_mul,abs_of_nonneg (sq_nonneg _),Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]

theorem sound {n : ℕ} {H Y X : Table} {u : ℕ → ℕ}
    (hc : correct n H Y X = true) (hp : cheap n Y X u = true) : Certificate n H := by
  refine ⟨embed n Y,embed n X,?_,?_⟩
  · intro i hi j hj
    unfold correct at hc
    have hrow := all_spec hc hi
    have he := all_spec hrow hj
    rw [beq_iff_eq] at he
    rw [total_eq_sum] at he
    rw [← he,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [embed,embed,Int.cast_mul]
    ring
  rw [cheap,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hk (k : ℕ) (h : k ∈ range n) :
      10000*root ((∑ i ∈ range n, |embed n Y k i|)*(∑ j ∈ range n, |embed n X k j|)) ≤ u k := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [embed_mass,embed_mass,mul_pow,root_cube (by positivity),mul_comm]
    have hc' := of_decide_eq_true (all_spec hp.1 (mem_range.mp h))
    exact_mod_cast hc'
  have hf := hp.2
  rw [total_eq_sum,total_eq_sum] at hf
  have hm : 1000*(∑ k ∈ range n, (u k:ℝ))^3 <
      1028*10000^3*(∑ i ∈ range n, ((n-i:ℕ):ℝ))^4 := by exact_mod_cast hf
  have hs : 10000 * cost n (embed n Y) (embed n X) ≤ ∑ k ∈ range n, (u k:ℝ) := by
    rw [cost,mul_sum]
    exact sum_le_sum hk
  have hn : 0 ≤ cost n (embed n Y) (embed n X) := by
    apply sum_nonneg
    intro k _
    rw [embed_mass,embed_mass]
    exact root_nn (by positivity)
  linarith only [hm,pow_le_pow_left₀ (by positivity) hs 3]

end

end CondensedDeepExt.Mixture
