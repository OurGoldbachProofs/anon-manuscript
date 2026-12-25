import CondensedAnalytic.LiquidTheory.RankOneSeries

/-! Auerbach expansion of successive dyadic differences. The block
[j] occupies at most 3·2^j coefficient slots. Count the occupied slots
by an injection into the natural numbers, without sorting the array. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
  {a C b γ p : ℝ}
variable {q r : ℕ → ℝ}

def level (j : ℕ) := 2^j - 1

lemma level_succ (j : ℕ) : level j + 1 = 2^j := Nat.sub_add_cancel (show 0 < (2:ℕ)^j by positivity)
lemma level_mono (j : ℕ) : level j ≤ level (j+1) :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) j.le_succ) _

def slot (p : ℕ × ℕ) : ℕ := 3 * 2^p.1 + p.2

lemma slot_before {i j m : ℕ} (hi : i < j) (hm : m < 3 * 2^i) (n : ℕ) :
    slot (i,m) < slot (j,n) := by
  have ht : 2^(i+1) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hi
  rw [pow_succ] at ht
  simp only [slot]
  omega

theorem slot_inj {p p' : ℕ × ℕ} (hp : p.2 < 3*2^p.1) (hp' : p'.2 < 3*2^p'.1)
    (h : slot p = slot p') : p = p' := by
  rcases p with ⟨i,m⟩
  rcases p' with ⟨j,n⟩
  rcases lt_trichotomy i j with hi|rfl|hj
  · exact False.elim ((slot_before hi hp n).ne h)
  · simp only [slot,add_right_inj] at h
    exact Prod.ext rfl h
  exact False.elim ((slot_before hj hp' m).ne h.symm)

theorem slot_profile {w : ℕ × ℕ → ℝ} (hw : ∀ j i, 3*2^j ≤ i → w (j,i) = 0)
    (hb : ∀ j i, w (j,i) ≤ 4 * q (level j)) (hq : Antitone q) (hr : ∀ n, 0 ≤ r n)
    (he : ∀ n, 4 * q (n/6) ≤ r n) : Dominated w r := by
  intro n s hs
  have hh (p : ℕ × ℕ) (hp : p ∈ s) : p.2 < 3 * 2^p.1 := by
    by_contra! h
    exact (hs p hp).not_ge ((hw _ _ h).le.trans (hr n))
  refine (card_le_card_of_injOn slot (t := range n) ?_
    (fun _ h _ h' eq => slot_inj (hh _ h) (hh _ h') eq)).trans (card_range n).le
  rintro ⟨j,i⟩ hp
  have hi := hh (j,i) hp
  have hl : level j < n/6 := by
    by_contra! he'
    exact (hs _ hp).not_ge ((hb _ _).trans
      ((mul_le_mul_of_nonneg_left (hq he') (by norm_num)).trans (he n)))
  have hj := level_succ j
  apply mem_range.mpr
  simp only [slot] at hi ⊢
  omega

theorem dyadic_differences (hq : Antitone q) (hp : ∀ j, 0 < q j)
    (ht : Tendsto q atTop (𝓝 0)) (h : ∀ j, an T j ≤ q j) :
    ∃ A : ℕ → E →L[ℝ] F, A 0 = 0 ∧ Tendsto A atTop (𝓝 T) ∧
      (∀ j, Low (A (j+1) - A j) (3*2^j)) ∧
      ∀ j, ‖A (j+1) - A j‖ ≤ 4 * q (level j) := by
  choose A hr he using fun j => an_approx ((h (level j)).trans_lt
    (show q (level j) < 2 * q (level j) by linarith [hp (level j)]))
  refine ⟨A,(show Low (A 0) 0 from hr 0).eq_zero,?_,?_,?_⟩
  · have hl : Tendsto level atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht' : Tendsto (fun j => 2 * q (level j)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using (ht.comp hl).const_mul (2:ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => norm_nonneg _) fun j => (norm_sub_rev _ _).le.trans (he j).le
  · intro j
    apply ((hr _).sub (hr _)).mono
    unfold level
    rw [pow_succ]
    omega
  · intro j
    calc
      _ ≤ ‖T - A (j+1)‖ + ‖T - A j‖ := by
        rw [norm_sub_rev T (A (j+1))]
        simpa only [dist_eq_norm] using dist_triangle (A (j+1)) T (A j)
      _ ≤ _ := by linarith [he (j+1), he j, hq (level_mono j)]

end CondensedAnalytic.LiquidTheory.Approx
