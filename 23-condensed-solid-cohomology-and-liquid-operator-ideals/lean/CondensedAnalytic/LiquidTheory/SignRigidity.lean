import CondensedAnalytic.LiquidTheory.RowFactor

/-! An explicit finite entropy bound for entrywise approximation
of a sign array. The conclusion quantifies over unrestricted real
factorizations, including ill-conditioned ones. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L : ℕ}

def sign (x : Bool) : ℝ := if x then 1 else -1
def classify (x : ℝ) : Bool := decide (0 ≤ x)

lemma abs_sign (x : Bool) : |sign x| = 1 := by cases x <;> simp [sign]

lemma mismatch {x y : ℝ} {s : Bool} (h : |x-y| ≤ 1/2)
    (hs : classify y ≠ s) : 1 ≤ 2 * |sign s - x| := by
  have he := abs_le.mp h
  cases s with
  | false =>
    have hy : 0 ≤ y := by simpa [classify] using hs
    simp only [sign,Bool.false_eq_true,ite_false]
    linarith [neg_le_abs (-1-x)]
  | true =>
    have hy : y < 0 := by simpa [classify] using hs
    simp only [sign,ite_true]
    linarith [le_abs_self (1-x)]

def Hard (s : Square n → Bool) (k e : ℕ) :=
  ∀ a : Square n → ℝ, RowRank a k → (e:ℝ) < 2 * ∑ z, |sign (s z) - a z|

lemma bounded_entries {s : Square n → Bool} {a : Square n → ℝ}
    (h : 2 * ∑ z, |sign (s z) - a z| ≤ (e:ℝ)) (z : Square n) : |a z| ≤ (e:ℝ) + 1 := by
  have ht := single_le_sum (f := fun i => |sign (s i) - a i|)
    (fun i _ => abs_nonneg _) (mem_univ z)
  have hd := abs_sub_abs_le_abs_sub (a z) (sign (s z))
  rw [abs_sub_comm,abs_sign] at hd
  linarith [abs_nonneg (sign (s z)-a z)]

lemma coord_card : Fintype.card (Coordinates n k L) = (2*L+1)^(2*k*n) := by
  simp only [Coordinates,Mesh,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add,
    ← pow_mul]
  congr 1
  ring

theorem hard_sign (hL : 0 < L) (hd : 4*k*(e+1) ≤ L)
    (h : (2*L+1)^(2*k*n) * (n*n+1)^e < 2^(n*n)) :
    ∃ s : Square n → Bool, Hard s k e := by
  let M := (e:ℝ)+1
  let test (c : Coordinates n k L) (z : Square n) := classify (synth M c z)
  obtain ⟨s,hs⟩ := missing (e := e) test (by
    rw [coord_card,show Fintype.card (Square n) = n*n by simp [Square]]; exact h)
  refine ⟨s,fun a ha => ?_⟩
  by_contra! hh
  obtain ⟨f,g,hf,hg,rfl⟩ := factor (show 0 ≤ M by unfold M; positivity) ha (bounded_entries hh)
  have he : 4*(k:ℝ)*M ≤ L := by unfold M; exact_mod_cast hd
  obtain ⟨c,hc⟩ := approximation (show 0 < M by unfold M; positivity) hL he f g hf hg
  have hx := sum_error_lower (test c) s (fun z => |sign (s z) - contract f g z|)
    (fun _ => abs_nonneg _) (fun z => mismatch (hc z))
  exact (hs c).not_ge (by exact_mod_cast hx.trans hh)

theorem Hard.scaled {s : Square n → Bool} (h : Hard s k e)
    {w : ℝ} (hw : 0 < w) (a : Square n → ℝ) (ha : RowRank a k) :
    (e:ℝ)*w < 2 * ∑ z, |w * sign (s z) - a z| := by
  have he (z) : |w * sign (s z) - a z| = |sign (s z) - w⁻¹ * a z| * w := by
    calc
      _ = |(sign (s z) - w⁻¹ * a z)*w| := by congr 1; field_simp
      _ = _ := by rw [abs_mul,abs_of_pos hw]
  simp_rw [he]
  rw [← sum_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_right (h _ (ha.scale w⁻¹)) hw

end CondensedAnalytic.LiquidTheory.Rigidity
