module

public import InterlacingAndEntropy.SpectralRayleigh
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

/-! Group the centre and its first neighbours into level zero.
Then every vertex has at most d-1 edges going to a higher level. -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def level (u x : V) : ℕ := G.dist x u - 1

def outward (u x : V) : Finset V :=
  (G.neighborFinset x).filter fun y => level G u x < level G u y

def layer (u : V) (i : ℕ) := univ.filter fun x => level G u x = i

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem predecessor (hc : G.Connected) {x u : V} (hne : x ≠ u) :
    ∃ y, G.Adj x y ∧ G.dist y u + 1 = G.dist x u := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x u
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ h p =>
    refine ⟨y, h, ?_⟩
    have ha := G.dist_le p
    have hb := hc.dist_triangle (u := x) (v := y) (w := u)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at hb
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem level_step {x y : V} (u : V) (h : G.Adj x y) :
    level G u y ≤ level G u x + 1 := by
  unfold level
  rw [SimpleGraph.dist_comm (u := y), SimpleGraph.dist_comm (u := x)]
  have ht := h.diff_dist_adj (u := u)
  omega

omit [DecidableEq V] in
theorem outward_card (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (u x : V) : #(outward G u x) ≤ d - 1 := by
  have hx : ∃ y ∈ G.neighborFinset x, ¬level G u x < level G u y := by
    by_cases hxu : x = u
    · subst x
      obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [hg.degree_eq]; omega)
      exact ⟨y, (G.mem_neighborFinset u y).mpr hy, by
        simp [level, SimpleGraph.dist_eq_one_iff_adj.mpr hy.symm]⟩
    obtain ⟨y, hy, hs⟩ := predecessor G hc hxu
    exact ⟨y, (G.mem_neighborFinset x y).mpr hy, by unfold level; omega⟩
  have hl : #(outward G u x) < #(G.neighborFinset x) := card_lt_card (filter_ssubset.mpr hx)
  rw [G.card_neighborFinset_eq_degree, hg.degree_eq] at hl
  omega

omit [DecidableEq V] in
theorem mem_outward {u x y : V} :
    y ∈ outward G u x ↔ G.Adj x y ∧ level G u x < level G u y := by
  simp [outward]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_layer {u x : V} {i : ℕ} :
    x ∈ layer G u i ↔ level G u x = i := by simp [layer]

omit [DecidableEq V] in
theorem layer_growth (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (u : V) (i : ℕ) :
    #(layer G u (i + 1)) ≤ #(layer G u i) * (d - 1) := by
  classical
  let s := layer G u i
  let t := layer G u (i+1)
  let f : V → V → ℕ := fun x y => if y ∈ outward G u x then 1 else 0
  have hin (y : V) (hy : y ∈ t) : 1 ≤ ∑ x ∈ s, f x y := by
    have hlev := (mem_layer G).mp hy
    have hne : y ≠ u := by
      intro hyu
      simp [level, hyu] at hlev
    obtain ⟨x, ha, hxy⟩ := predecessor G hc hne
    have hx : level G u x = i := by unfold level at *; omega
    have hm := (mem_outward G (u := u)).mpr ⟨ha.symm, by omega⟩
    have h1 : f x y = 1 := ite_eq_left hm
    exact h1 ▸ (single_le_sum (s := s) (f := fun z => f z y) (fun _ _ => Nat.zero_le _)
      ((mem_layer G).mpr hx))
  have hout (x : V) : ∑ y ∈ t, f x y ≤ d - 1 := by
    refine le_trans ?_ (outward_card G hc hg hd u x)
    unfold f
    rw [sum_boole, Nat.cast_id]
    exact card_le_card fun y hy => (mem_filter.mp hy).2
  calc
    #t = ∑ _ ∈ t, 1 := by simp
    _ ≤ ∑ y ∈ t, ∑ x ∈ s, f x y := sum_le_sum hin
    _ = ∑ x ∈ s, ∑ y ∈ t, f x y := sum_comm
    _ ≤ ∑ _ ∈ s, (d-1) := sum_le_sum fun x _ => hout x
    _ = _ := by simp [s]

/-- Scale the test vector to 1 on the outermost layer. -/
def radial (u : V) (r : ℝ) (m : ℕ) (x : V) : ℝ :=
  if level G u x ≤ m then r ^ (m - level G u x) else 0

omit [DecidableEq V] in
theorem layer_lower (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (u : V) {r : ℝ} (hr : r^2 = (d:ℝ) - 1) (m : ℕ) :
    (m + 1 : ℝ) * #(layer G u m) ≤ radial G u r m ⬝ᵥ radial G u r m := by
  let w : ℕ → ℝ := fun i => (#(layer G u i) : ℝ) * (r^(m-i))^2
  have hstep (i) (hi : i < m) : w (i + 1) ≤ w i := by
    have he : (#(layer G u (i+1)) : ℝ) ≤ #(layer G u i) * r^2 := by
      rw [hr, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
      exact_mod_cast layer_growth G hc hg hd u i
    unfold w
    rw [show m-i = (m-(i+1))+1 by omega, pow_succ r (m-(i+1)), mul_pow, mul_comm _ (r^2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have hw (i) (hi : i ≤ m) : w m ≤ w i := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact ih.trans (hstep i hi)
  calc
    _ = ∑ _ ∈ range (m+1), w m := by simp [w]
    _ ≤ ∑ i ∈ range (m+1), w i := sum_le_sum fun i hi =>
      hw i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = ∑ i ∈ range (m+1), ∑ x, if level G u x = i then (r^(m-i))^2 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      unfold dotProduct
      apply sum_congr rfl
      intro x _
      simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff]
      unfold radial
      split <;> simp [sq]

end InterlacingAndEntropy.Spectral
