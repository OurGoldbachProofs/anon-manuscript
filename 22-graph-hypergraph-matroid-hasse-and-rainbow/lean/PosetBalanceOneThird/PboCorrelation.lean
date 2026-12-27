import PosetBalanceOneThird.PboIdeals
import Mathlib.Combinatorics.SetFamily.FourFunctions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

variable [Fintype α]

theorem initial_transfer (x : α) (w : Finset α → ℕ) :
    ∑ s, mass x s * w s = ∑ l ∈ orders Finset.univ, w (initial x l) := by
  rw [← Finset.sum_fiberwise _ (initial x)]
  apply Finset.sum_congr rfl
  intro s _
  exact (Finset.sum_const_nat fun l hl => congrArg w (Finset.mem_filter.mp hl).2).symm

/-- Positive association for any two increasing statistics of the ideal before x. -/
theorem initial_fkg (x : α) (f g : Finset α → ℕ) (hf : Monotone f) (hg : Monotone g) :
    (∑ l ∈ orders Finset.univ, f (initial x l)) * (∑ l ∈ orders Finset.univ, g (initial x l)) ≤
      ways (Finset.univ : Finset α) *
      ∑ l ∈ orders Finset.univ, f (initial x l) * g (initial x l) := by
  have h := fkg f g (mass x) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) hf hg (mass_product x)
  have he := initial_transfer x (fun _ => 1)
  simp only [mul_one,Finset.sum_const,smul_eq_mul] at he
  rw [initial_transfer,initial_transfer,initial_transfer,he] at h
  exact h

theorem initial_iff (x y : α) {l : List α} (hl : l ∈ orders Finset.univ) :
    y ∈ initial x l ↔ l.idxOf y < l.idxOf x := by
  obtain ⟨u,v,rfl,hx,he,_⟩ := ext_decompose (mem_orders.mp hl) x
  rw [he,List.mem_toFinset,List.idxOf_append_of_notMem hx,List.idxOf_cons_self,add_zero]
  by_cases hy : y ∈ u
  · rw [List.idxOf_append_of_mem hy]
    exact List.idxOf_lt_length_iff.symm
  rw [List.idxOf_append_of_notMem hy]
  exact iff_of_false hy (by omega)

def jointVotes (s : Finset α) (x y z : α) : ℕ :=
  ((orders s).filter fun l => l.idxOf y < l.idxOf x ∧ l.idxOf z < l.idxOf x).card

theorem shepp_xyz (x y z : α) :
    votes Finset.univ y x * votes Finset.univ z x ≤
      ways (Finset.univ : Finset α) * jointVotes Finset.univ x y z := by
  let f (a : α) := fun s : Finset α => if a ∈ s then (1:ℕ) else 0
  have hm (a : α) : Monotone (f a) := by
    intro s t h
    by_cases e : a ∈ s
    · simp [f,e,show a ∈ t from h e]
    simp [f,e]
  have he (a : α) :
      (∑ l ∈ orders Finset.univ, f a (initial x l)) = votes Finset.univ a x := by
    unfold votes
    simp only [f,Finset.sum_boole,Nat.cast_id]
    exact congrArg Finset.card (Finset.filter_congr fun _ hl => initial_iff x a hl)
  have h := initial_fkg x _ _ (hm y) (hm z)
  rw [he,he] at h
  have eq : (∑ l ∈ orders Finset.univ, f y (initial x l) * f z (initial x l)) =
      jointVotes Finset.univ x y z := by
    have ev (l : List α) (hl : l ∈ orders Finset.univ) :
        f y (initial x l) * f z (initial x l) =
        if l.idxOf y < l.idxOf x ∧ l.idxOf z < l.idxOf x then (1 : ℕ) else 0 := by
      simp only [f,initial_iff _ _ hl]
      split_ifs <;> first | decide | tauto
    rw [Finset.sum_congr rfl ev,Finset.sum_boole,Nat.cast_id]
    rfl
  rwa [eq] at h

end
end PosetBalanceOneThird
