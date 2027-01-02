module
public import SparseProgressionsJ4.CoreLemmasWeights
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4

theorem crossing {m : ℕ} (i : Fin m) {x y : ℝ} (h : x ≤ y)
    (hne : ⌊x + (i.val:ℝ)/m⌋ ≠ ⌊y + (i.val:ℝ)/m⌋) :
    ∃ t : ℤ, m*x < (m:ℝ)*t-i.val ∧ (m:ℝ)*t-i.val ≤ m*y := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  refine ⟨⌊y + (i.val:ℝ)/m⌋, ?_, ?_⟩
  · have ht := (Int.floor_mono (add_le_add_left h ((i.val:ℝ)/m))).lt_of_ne hne
    have he := Int.lt_floor_add_one (x + (i.val:ℝ)/m)
    have hc : (⌊x + (i.val:ℝ)/m⌋:ℝ) + 1 ≤ ⌊y + (i.val:ℝ)/m⌋ := by exact_mod_cast ht
    have hh := he.trans_le hc
    replace hh := mul_lt_mul_of_pos_left hh hm
    rw [mul_add, mul_div_cancel₀ _ hm.ne'] at hh
    linarith
  · have he := Int.floor_le (y + (i.val:ℝ)/m)
    replace he := mul_le_mul_of_nonneg_left he hm.le
    rw [mul_add, mul_div_cancel₀ _ hm.ne'] at he
    linarith

theorem uniqueCrossing {m : ℕ} {x y : ℝ} (h : (m:ℝ)*|x-y| < 1) (i j : Fin m)
    (hi : ⌊x + (i.val:ℝ)/m⌋ ≠ ⌊y + (i.val:ℝ)/m⌋)
    (hj : ⌊x + (j.val:ℝ)/m⌋ ≠ ⌊y + (j.val:ℝ)/m⌋) : i = j := by
  wlog he : x ≤ y generalizing x y
  · rw [abs_sub_comm] at h
    exact this h hi.symm hj.symm (le_of_not_ge he)
  obtain ⟨a,ha,ha'⟩ := crossing i he hi
  obtain ⟨b,hb,hb'⟩ := crossing j he hj
  rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
  have e : (m:ℤ)*a-i.val = (m:ℤ)*b-j.val := by
    have h₁ : (m:ℤ)*a-i.val < (m:ℤ)*b-j.val+1 := by
      exact_mod_cast (show (m:ℝ)*a-i.val < (m:ℝ)*b-j.val+1 by linarith)
    have h₂ : (m:ℤ)*b-j.val < (m:ℤ)*a-i.val+1 := by
      exact_mod_cast (show (m:ℝ)*b-j.val < (m:ℝ)*a-i.val+1 by linarith)
    omega
  have eq : (i.val:ℤ) = j.val + (a-b)*(m:ℤ) := by linarith
  have ht := congrArg (fun z : ℤ => z % m) eq
  simp only [Int.add_mul_emod_self_right] at ht
  norm_cast at ht
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at ht
  exact Fin.ext (by exact_mod_cast ht)

theorem shiftedCancellation (k : ℕ) (x y : ℝ) (color : Fin (2*k) → ℤ → Bool)
    (h : (2*k : ℝ)*|x-y| < 1) :
    let A := Finset.univ.filter (fun i : Fin (2*k) =>
      color i ⌊x + (i.val : ℝ)/(2*k)⌋ = true)
    let B := Finset.univ.filter (fun i : Fin (2*k) =>
      color i ⌊y + (i.val : ℝ)/(2*k)⌋ = false)
    (if k < A.card then 1 else 0 : ℕ) * (if k < B.card then 1 else 0) = 0 := by
  intro A B
  apply majority
  apply Finset.card_le_one.mpr
  have aux (i : Fin (2*k)) (hi : i ∈ A ∩ B) :
      ⌊x + (i.val:ℝ)/((2*k:ℕ):ℝ)⌋ ≠ ⌊y + (i.val:ℝ)/((2*k:ℕ):ℝ)⌋ := by
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
    have a := (Finset.mem_filter.mp ha).2
    have b := (Finset.mem_filter.mp hb).2
    push_cast
    intro e
    rw [e, b] at a
    contradiction
  intro i hi j hj
  exact uniqueCrossing (by push_cast; exact h) i j (aux i hi) (aux j hj)

end SparseProgressionsJ4
