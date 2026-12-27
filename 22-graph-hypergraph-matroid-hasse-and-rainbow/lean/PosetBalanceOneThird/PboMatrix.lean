import PosetBalanceOneThird.PboPeel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]

def proj (z : α) (s : Finset α) (i j : Move α) : Move α :=
  if ready z s j then j else i

variable [Fintype α] (z : α) (s : Finset α) (u : Bool → ℝ) (f : Finset α → ℝ)

/-- Count the two successive deletions. A newly available second letter contributes
to the diagonal of the first letter. -/
def chart (i j : Move α) : ℝ :=
  if ready z s i then
    ∑ k : Move α, if ready z (cut s i) k then
      if proj z s i k = j then u i.1 * (u k.1 * f (cut (cut s i) k)) else 0
    else 0
  else 0

theorem chart_row (x : Move α → ℝ) (i : Move α) :
    row (chart z s u f) x i =
    if ready z s i then u i.1 * ∑ k : Move α, if ready z (cut s i) k then
        u k.1 * f (cut (cut s i) k) * x (proj z s i k) else 0
    else 0 := by
  by_cases hi : ready z s i
  · simp only [row, chart, hi, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ready z (cut s i) k
    · simp only [hk, ↓reduceIte, ite_mul, zero_mul, Fintype.sum_ite_eq, mul_assoc]
    simp [hk]
  simp [row, chart, hi]

theorem chart_degree (i : Move α) :
    row (chart z s u f) 1 i =
      if ready z s i then u i.1 * step z u f (cut s i) else 0 := by
  simp only [chart_row, Pi.one_apply, mul_one, step]

theorem chart_total :
    form (chart z s u f) 1 1 = step z u (step z u f) s := by
  simp only [form, chart_degree, Pi.one_apply, one_mul, step]

theorem chart_off (i j : Move α) (hne : i ≠ j) :
    chart z s u f i j =
      if both z s i j then u i.1 * (u j.1 * f (cut (cut s i) j)) else 0 := by
  by_cases hi : ready z s i
  · simp only [chart, hi, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hj : ready z s j
      · by_cases e : i.2 = j.2
        · have h : ¬ ready z (cut s i) j := fun hj' => cut_ne hj' e.symm
          simp [both, h, e]
        simp [proj, both, hi, hj, e, cut_ready hj (Ne.symm e)]
      simp [proj, both, hj, hne]
    · intro k _ hk
      simp only [proj]
      split_ifs <;> rfl
    · simp
  simp [chart, both, hi]

theorem chart_symm : symmM (chart z s u f) := by
  intro i j
  by_cases h : i = j
  · rw [h]
  rw [chart_off _ _ _ _ _ _ h, chart_off _ _ _ _ _ _ (Ne.symm h), cut_comm s j i]
  by_cases he : both z s i j
  · simp only [he, both_flip he, ↓reduceIte]; ring
  have hn : ¬ both z s j i := fun h' => he (both_flip h')
  simp [he, hn]

theorem chart_scale (x y : Move α → ℝ) :
    form (chart z s u f) x y =
      form (chart z s 1 f) (fun i => u i.1 * x i) (fun i => u i.1 * y i) := by
  simp only [form, chart_row, Pi.one_apply, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ready z s i
  · simp only [hi, ↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : ready z (cut s i) j
    · have e : (proj z s i j).1 = j.1 := by
        unfold proj
        split
        · rfl
        next hn => exact same_side hi hj hn
      simp only [hj, ↓reduceIte, e]
      ring
    simp [hj]
  simp [hi]

theorem rescale (hu : ∀ b, 0 < u b) (h : hyp (chart z s u f)) (v : Bool → ℝ) :
    hyp (chart z s v f) := by
  let liftX (x : Move α → ℝ) := fun i : Move α => v i.1 * x i / u i.1
  have he (x y : Move α → ℝ) :
      form (chart z s v f) x y = form (chart z s u f) (liftX x) (liftX y) := by
    rw [chart_scale z s v, chart_scale z s u]
    simp only [liftX, mul_div_cancel₀ _ (hu _).ne']
  intro x y hx
  rw [he] at hx
  rw [he, he, he]
  exact h _ _ hx

theorem chart_nonneg (hu : ∀ b, 0 < u b)
    (hf : ∀ t : Finset α, t.card + 2 = s.card → 0 < f t)
    (i j : Move α) : 0 ≤ chart z s u f i j := by
  unfold chart
  split
  next hi =>
    apply Finset.sum_nonneg
    intro k _
    split
    next hk =>
      split
      · have e := cut_len hi
        have a := cut_len hk
        have := Finset.card_pos.mpr ⟨_,hk.1⟩
        exact (mul_pos (hu _) (mul_pos (hu _) (hf _ (by omega)))).le
      exact le_rfl
    exact le_rfl
  exact le_rfl

theorem chart_connected (hu : ∀ b, 0 < u b)
    (hf : ∀ t : Finset α, t.card + 2 = s.card → 0 < f t)
    (hc : 2 ≤ s.card) : connectedM (chart z s u f) := by
  intro x hx i j hi hj
  have he (a b : Move α) (h : both z s a b) : x a = x b := by
    apply hx
    rw [chart_off _ _ _ _ _ _ (fun e => h.2.2 (congrArg Prod.snd e)), ite_eq_left h]
    apply mul_pos (hu _)
    apply mul_pos (hu _)
    apply hf
    rw [cut_len (cut_ready h.2.1 h.2.2.symm), cut_len h.1]
    omega
  have ha : ready z s i := by
    by_contra hn
    simp [chart_degree, hn] at hi
  have hb : ready z s j := by
    by_contra hn
    simp [chart_degree, hn] at hj
  by_cases h : i.2 = j.2
  · by_cases eq : i = j
    · rw [eq]
    obtain ⟨k,hk⟩ := exists_ready z (s := cut s i)
      (Finset.card_pos.mp (by rw [cut_len ha]; omega))
    have hkr := isolated ha hb h eq hk
    exact (he i k ⟨ha,hkr,(cut_ne hk).symm⟩).trans
      (he k j ⟨hkr,hb,by rw [← h]; exact cut_ne hk⟩)
  exact he i j ⟨ha,hb,h⟩

/-- Inheritance of the row functional on projecting a daughter chart. -/
theorem inherit_row (x : Move α → ℝ) (i : Move α) (hi : ready z s i) :
    row (chart z s u (step z u f)) x i =
      u i.1 * form (chart z (cut s i) u f) (x ∘ proj z s i) 1 := by
  rw [chart_row, ite_eq_left hi]
  simp only [form, chart_degree, Function.comp_apply, mul_ite, mul_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring


end
end PosetBalanceOneThird
