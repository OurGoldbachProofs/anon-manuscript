import PosetBalanceOneThird.PboAtlas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α]

abbrev Move (α : Type*) := Bool × α

/-- False removes the first letter. True removes the last letter. -/
def blocks (i : Move α) (a : α) : Prop := if i.1 then i.2 < a else a < i.2

instance instBlocks [DecidableLT α] (i : Move α) (a : α) : Decidable (blocks i a) := by
  unfold blocks
  infer_instance

def ready (z : α) (s : Finset α) (i : Move α) : Prop :=
  i.2 ∈ s ∧ ¬ blocks i z ∧ ∀ a ∈ s, ¬ blocks i a

instance instReady [DecidableEq α] [DecidableLT α] (z : α) (s : Finset α) (i : Move α) : Decidable (ready z s i) := by
  unfold ready
  infer_instance

def cut [DecidableEq α] (s : Finset α) (i : Move α) : Finset α := s.erase i.2

def both (z : α) (s : Finset α) (i j : Move α) : Prop :=
  ready z s i ∧ ready z s j ∧ i.2 ≠ j.2

instance instBoth [DecidableEq α] [DecidableLT α] (z : α) (s : Finset α) (i j : Move α) : Decidable (both z s i j) := by
  unfold both
  infer_instance

variable {z : α} {s : Finset α} {i j k : Move α}

theorem both_flip (h : both z s i j) : both z s j i := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem exists_ready (z : α) (h : s.Nonempty) : ∃ i, ready z s i := by
  obtain ⟨a,ha,hmin⟩ := Finset.exists_minimal h
  by_cases he : z < a
  · obtain ⟨b,hab,hb,hmax⟩ := s.exists_le_maximal ha
    exact ⟨(true,b), hb, fun e => (he.trans_le hab).asymm e,
      fun x hx => by
        change ¬ b < x
        exact fun e => e.not_ge (hmax hx e.le)⟩
  exact ⟨(false,a), ha, he, fun x hx => by
    change ¬ x < a
    exact fun e => e.not_ge (hmin hx e.le)⟩

theorem cut_comm {β : Type*} [DecidableEq β] (t : Finset β) (a b : Move β) :
    cut (cut t a) b = cut (cut t b) a := Finset.erase_right_comm

variable [DecidableEq α]

theorem cut_ready (hj : ready z s j) (hne : j.2 ≠ i.2) :
    ready z (cut s i) j :=
  ⟨Finset.mem_erase.mpr ⟨hne, hj.1⟩, hj.2.1,
    fun a ha => hj.2.2 a (Finset.mem_of_mem_erase ha)⟩

theorem cut_ne (hj : ready z (cut s i) j) : j.2 ≠ i.2 :=
  (Finset.mem_erase.mp hj.1).1

theorem cut_len (hi : ready z s i) : (cut s i).card = s.card - 1 :=
  Finset.card_erase_of_mem hi.1

theorem newly (hj : ready z (cut s i) j) (h : ¬ ready z s j) : blocks j i.2 := by
  by_contra hn
  apply h
  refine ⟨Finset.mem_of_mem_erase hj.1, hj.2.1, fun a ha => ?_⟩
  by_cases he : a = i.2
  · exact he ▸ hn
  exact hj.2.2 a (Finset.mem_erase.mpr ⟨he,ha⟩)

theorem same_side (hi : ready z s i) (hj : ready z (cut s i) j)
    (h : ¬ ready z s j) : i.1 = j.1 := by
  have hb := newly hj h
  have ha := hi.2.2 j.2 (Finset.mem_of_mem_erase hj.1)
  cases a : i.1 <;> cases b : j.1 <;> simp_all only [blocks, Bool.false_eq_true,
    ↓reduceIte] <;> contradiction

theorem isolated (hi : ready z s i) (hj : ready z s j) (he : i.2 = j.2)
    (hne : i ≠ j) (hk : ready z (cut s i) k) : ready z s k := by
  by_contra hn
  have hb := newly hk hn
  have ha := hi.2.2 k.2 (Finset.mem_of_mem_erase hk.1)
  have hc := hj.2.2 k.2 (Finset.mem_of_mem_erase hk.1)
  have hd : i.1 ≠ j.1 := fun e => hne (Prod.ext e he)
  cases a : i.1 <;> cases b : j.1 <;> cases c : k.1 <;>
    simp only [blocks, a, b, c, he, Bool.false_eq_true, ↓reduceIte] at ha hb hc hd <;>
    contradiction

variable [Fintype α] [DecidableLT α]

def step (z : α) (u : Bool → ℝ) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ i : Move α, if ready z s i then u i.1 * f (cut s i) else 0

def paths (z : α) : List (Bool → ℝ) → Finset α → ℝ
  | [] => fun _ => 1
  | u :: us => step z u (paths z us)

theorem paths_pos (us : List (Bool → ℝ)) (hw : ∀ u ∈ us, ∀ b, 0 < u b)
    (hl : us.length ≤ s.card) : 0 < paths z us s := by
  induction us generalizing s with
  | nil => exact zero_lt_one
  | cons u us ih =>
    rw [List.length_cons] at hl
    have ok (i : Move α) (hi : ready z s i) : 0 < u i.1 * paths z us (cut s i) :=
      mul_pos (hw u (List.mem_cons_self ..) _)
        (ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) (by rw [cut_len hi]; omega))
    obtain ⟨i,hi⟩ := exists_ready z (s := s) (Finset.card_pos.mp (by omega))
    apply Finset.sum_pos' (s := Finset.univ)
    · intro j _
      split
      next h => exact (ok j h).le
      exact le_rfl
    exact ⟨i, Finset.mem_univ _, by simpa only [hi, ↓reduceIte] using ok i hi⟩

end
end PosetBalanceOneThird
