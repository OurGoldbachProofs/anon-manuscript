import CondensedApex.LowerDecompositions

/-! The normalized minimum of seven explicit decompositions has a strict
local maximum with five independent conditions on the two tails and a
further condition on the heads. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

def bestPair (a : ℝ) (u v : Vec) :=
  min (paired a u v 1) (min (paired a u v 2) (paired a u v 3))

def envelope (a : ℝ) (u v : Vec) :=
  min (pivot a u v) (min (bestPair a u v) (bestPair a v u))

variable {a t : ℝ} {u v : Vec}

lemma best_le (i : I) (h : i ≠ 0) : bestPair a u v ≤ paired a u v i := by
  have hix := (by decide : ∀ l : I, l ≠ 0 → l = 1 ∨ l = 2 ∨ l = 3) i h
  unfold bestPair
  rcases hix with rfl|rfl|rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma attain_min {p q : ℝ} (hp : attain a u v p) (hq : attain a u v q) :
    attain a u v (min p q) := by
  rcases min_choice p q with h|h <;> rw [h] <;> assumption

lemma best_attain (a : ℝ) (u v : Vec) : attain a u v (bestPair a u v) :=
  attain_min (paired_attain _ _ _ _ (by decide)) (attain_min
    (paired_attain _ _ _ _ (by decide)) (paired_attain _ _ _ _ (by decide)))

theorem envelope_realized (a : ℝ) (u v : Vec) : realized a u v (envelope a u v) :=
  realize (attain_min (pivot_attain _ _ _)
    (attain_min (best_attain ..) (swap_attain (best_attain ..))))

lemma center_cost (meet : splitCost a = pivotCost a) : envelope a 0 0 = splitCost a := by
  have h (i : I) : paired a 0 0 i = splitCost a := by
    simp only [paired,high,normSq,solo,rest,Pi.zero_apply,add_zero,one_pow,one_mul,
      splitCost,F,P]
    ring_nf
  have h' : pivot a 0 0 = splitCost a := by
    rw [meet]
    simp only [pivot,high,normSq,solo,rest,Pi.zero_apply,add_zero,one_pow,mul_one,
      pivotCost,F]
    ring_nf
  simp [envelope,bestPair,h,h']

theorem strict_envelope (ha : window a) (meet : splitCost a = pivotCost a)
    (cent : ∑ i, u i = 0) (cent' : ∑ i, v i = 0)
    (small : ∀ i, |u i| ≤ 1/10^7) (small' : ∀ i, |v i| ≤ 1/10^7)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    envelope a u v < envelope a 0 0 := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i : I => max |u i| |v i|)
    Finset.univ_nonempty
  let r := max |u k| |v k|
  have hu (i : I) : |u i| ≤ r := (le_max_left _ _).trans (hk i (Finset.mem_univ _))
  have hv (i : I) : |v i| ≤ r := (le_max_right _ _).trans (hk i (Finset.mem_univ _))
  have hp : 0 < r := by
    by_contra! h
    rcases hne with h₁|h₁
    · exact h₁ (funext fun i => abs_nonpos_iff.mp ((hu i).trans h))
    exact h₁ (funext fun i => abs_nonpos_iff.mp ((hv i).trans h))
  have hr : r ≤ 1/10^7 := max_le (small k) (small' k)
  have hmax : ∃ i, r ≤ |u i| ∨ r ≤ |v i| := by
    refine ⟨k,?_⟩
    rcases max_choice |u k| |v k| with h|h
    · exact .inl h.le
    exact .inr h.le
  rw [Fin.sum_univ_four] at cent cent'
  rw [center_cost meet]
  unfold envelope
  rcases strict_drop ha meet ⟨hp,hr,cent,hu⟩ ⟨hp,hr,cent',hv⟩ hmax with h|⟨i,hi,h⟩|⟨i,hi,h⟩
  · exact (min_le_left _ _).trans_lt h
  · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt ((best_le i hi).trans_lt h))
  exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((best_le i hi).trans_lt h))

theorem center_exists :
    ∃ a, window a ∧ splitCost a = pivotCost a ∧
      (∀ u v : Vec, (∑ i, u i) = 0 → (∑ i, v i) = 0 →
        (∀ i, |u i| ≤ 1/10^7) → (∀ i, |v i| ≤ 1/10^7) → (u ≠ 0 ∨ v ≠ 0) →
        envelope a u v < envelope a 0 0 ∧ realized a u v (envelope a u v)) := by
  obtain ⟨a,ha,he⟩ := meeting
  exact ⟨a,ha,he,fun _ _ h k s z t =>
    ⟨strict_envelope ha he h k s z t,envelope_realized ..⟩⟩

end CondensedApex.Rigidity
