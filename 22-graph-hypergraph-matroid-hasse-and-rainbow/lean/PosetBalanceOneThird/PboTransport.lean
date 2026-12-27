import PosetBalanceOneThird.PboMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
variable (z : α) (s : Finset α) (u : Bool → ℝ) (f : Finset α → ℝ)

variable (x : Move α → ℝ)

def loss (i j : Move α) : ℝ :=
  if both z s i j then u i.1 * (u j.1 * f (cut (cut s i) j)) * (x i - x j)^2 else 0

theorem chart_loss [Fintype α] :
    (∑ i, ∑ j, loss z s u f x i j) =
      2 * ((∑ i, x i ^ 2 * row (chart z s u f) 1 i) - form (chart z s u f) x x) := by
  rw [← form_energy _ (chart_symm z s u f)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j; simp [loss]
  rw [chart_off _ _ _ _ _ _ e]
  simp [loss,ite_mul]

def ticket (i j k : Move α) : ℝ :=
  u i.1 * (u j.1 * (u k.1 * f (cut (cut (cut s i) j) k))) * (x i - x j)^2

def budget (i j k : Move α) : ℝ :=
  if both z s i j ∧ ready z (cut (cut s i) j) k then ticket s u f x i j k else 0

theorem sum_budget [Fintype α] (i j : Move α) :
    (∑ k, budget z s u f x i j k) = loss z s u (step z u f) x i j := by
  by_cases h : both z s i j
  · simp only [loss, budget, h, true_and, ↓reduceIte, step, Finset.mul_sum, Finset.sum_mul,
      ticket, mul_ite, mul_zero, ite_mul, zero_mul]
  simp [loss,budget,h]

def child (k i j : Move α) : ℝ :=
  if ready z s k then u k.1 * loss z (cut s k) u f (x ∘ proj z s k) i j else 0

def oldPair (k i j : Move α) : ℝ :=
  if ready z s i ∧ ready z s j then child z s u f x k i j else 0

def newRight (k i j : Move α) : ℝ :=
  if ready z s i ∧ ¬ ready z s j then child z s u f x k i j else 0

def newLeft (k i j : Move α) : ℝ :=
  if ¬ ready z s i ∧ ready z s j then child z s u f x k i j else 0

theorem child_split (k i j : Move α) :
    child z s u f x k i j =
      oldPair z s u f x k i j + newRight z s u f x k i j + newLeft z s u f x k i j := by
  by_cases hi : ready z s i <;> by_cases hj : ready z s j <;>
    simp [oldPair,newRight,newLeft,hi,hj]
  simp [child,loss,proj,hi,hj]

theorem oldPair_pay (i j k : Move α) (h : oldPair z s u f x k i j ≠ 0) :
    ready z s k ∧ oldPair z s u f x k i j = budget z s u f x i j k := by
  by_cases ha : ready z s i ∧ ready z s j
  case neg => simp [oldPair,ha] at h
  by_cases hb : ready z s k
  case neg => simp [oldPair,child,hb] at h
  by_cases hc : both z (cut s k) i j
  case neg => simp [oldPair,child,loss,hc] at h
  have hd : both z s i j := ⟨ha.1,ha.2,hc.2.2⟩
  have he := cut_ready (cut_ready hb (cut_ne hc.1).symm) (cut_ne hc.2.1).symm
  refine ⟨hb,?_⟩
  simp only [oldPair,child,loss,budget,ticket,ha,hb,hc,hd,he,and_self,↓reduceIte,
    Function.comp_apply,proj]
  rw [cut_comm s k i, cut_comm (cut s i) k j]
  ring

theorem newRight_pay (i j k : Move α) (h : newRight z s u f x j i k ≠ 0) :
    ¬ ready z s k ∧ ready z (cut s j) k ∧ newRight z s u f x j i k = budget z s u f x i j k := by
  by_cases ha : ready z s i ∧ ¬ ready z s k
  case neg => simp [newRight,ha] at h
  by_cases hb : ready z s j
  case neg => simp [newRight,child,hb] at h
  by_cases hc : both z (cut s j) i k
  case neg => simp [newRight,child,loss,hc] at h
  have hd : both z s i j := ⟨ha.1,hb,cut_ne hc.1⟩
  have he : ready z (cut (cut s i) j) k := by
    rw [cut_comm]
    exact cut_ready hc.2.1 hc.2.2.symm
  refine ⟨ha.2,hc.2.1,?_⟩
  simp only [newRight,child,loss,budget,ticket,hb,hc,hd,he,and_self,↓reduceIte,
    Function.comp_apply,proj,ha.1,ha.2, not_false_eq_true]
  rw [cut_comm s j i]
  ring

theorem newLeft_pay (i j k : Move α) (h : newLeft z s u f x i k j ≠ 0) :
    ¬ ready z s k ∧ ready z (cut s i) k ∧ newLeft z s u f x i k j = budget z s u f x i j k := by
  by_cases ha : ¬ ready z s k ∧ ready z s j
  case neg => simp [newLeft,ha] at h
  by_cases hb : ready z s i
  case neg => simp [newLeft,child,hb] at h
  by_cases hc : both z (cut s i) k j
  case neg => simp [newLeft,child,loss,hc] at h
  have hd : both z s i j := ⟨hb,ha.2,(cut_ne hc.2.1).symm⟩
  have he := cut_ready hc.1 hc.2.2
  refine ⟨ha.1,hc.1,?_⟩
  simp only [newLeft,child,loss,budget,ticket,hb,hc,hd,he,and_self,↓reduceIte,
    Function.comp_apply,proj,ha.1,ha.2, not_false_eq_true]
  rw [cut_comm (cut s i) k j]
  ring

/-- A third letter can be released by either of two distinct deletions,
but if both suffice then the letter was already available. -/
theorem pay (hf : ∀ t : Finset α, t.card + 3 = s.card → 0 < f t)
    (hu : ∀ b, 0 < u b) (i j k : Move α) :
    oldPair z s u f x k i j + newRight z s u f x j i k + newLeft z s u f x i k j ≤
      budget z s u f x i j k := by
  have hz : 0 ≤ budget z s u f x i j k := by
    unfold budget
    split
    next h =>
      have hj := cut_ready h.1.2.1 h.1.2.2.symm
      have hl := Finset.card_pos.mpr ⟨_,h.2.1⟩
      have e := cut_len h.1.1
      have d := cut_len hj
      have c := cut_len h.2
      exact mul_nonneg (mul_pos (hu _) (mul_pos (hu _)
        (mul_pos (hu _) (hf _ (by omega)) ))).le (sq_nonneg _)
    exact le_rfl
  by_cases ha : oldPair z s u f x k i j = 0
  · rw [ha, zero_add]
    by_cases hb : newRight z s u f x j i k = 0
    · rw [hb, zero_add]
      by_cases hc : newLeft z s u f x i k j = 0
      · exact hc.le.trans hz
      exact (newLeft_pay z s u f x i j k hc).2.2.le
    obtain ⟨hn,hj,he⟩ := newRight_pay z s u f x i j k hb
    have hne : i.2 ≠ j.2 := by
      intro e
      have hd : ¬ both z s i j := fun h => h.2.2 e
      exact hb (he.trans (by simp [budget,hd]))
    have hc : newLeft z s u f x i k j = 0 := by
      by_contra hp
      have hi := (newLeft_pay z s u f x i j k hp).2.1
      exact hi.2.2 _ (Finset.mem_erase.mpr ⟨hne.symm,by
        by_contra hm
        exact hb (by simp [newRight,child,show ¬ ready z s j from fun h => hm h.1])⟩)
          (newly hj hn)
    rw [hc, add_zero, he]
  obtain ⟨hk,he⟩ := oldPair_pay z s u f x i j k ha
  simp [he,newRight,newLeft,hk]

theorem transport [Fintype α] (hf : ∀ t : Finset α, t.card + 3 = s.card → 0 < f t)
    (hu : ∀ b, 0 < u b) :
    (∑ k : Move α, if ready z s k then u k.1 *
      ∑ i, ∑ j, loss z (cut s k) u f (x ∘ proj z s k) i j else 0) ≤
      ∑ i, ∑ j, loss z s u (step z u f) x i j := by
  have ea (k : Move α) :
      (if ready z s k then u k.1 * ∑ i, ∑ j, loss z (cut s k) u f (x ∘ proj z s k) i j
        else 0) = ∑ i, ∑ j, child z s u f x k i j := by
    by_cases h : ready z s k <;> simp [child,h,Finset.mul_sum]
  have eb : (∑ k, ∑ i, ∑ j, oldPair z s u f x k i j) =
      ∑ i, ∑ j, ∑ k, oldPair z s u f x k i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have ec : (∑ k, ∑ i, ∑ j, newRight z s u f x k i j) =
      ∑ i, ∑ k, ∑ j, newRight z s u f x k i j := Finset.sum_comm
  have ed : (∑ k, ∑ i, ∑ j, newLeft z s u f x k i j) =
      ∑ k, ∑ j, ∑ i, newLeft z s u f x k i j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [ea,child_split,Finset.sum_add_distrib]
  rw [eb,ec,ed]
  simp only [← Finset.sum_add_distrib, ← sum_budget]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => pay z s u f x hf hu i j k

end
end PosetBalanceOneThird
