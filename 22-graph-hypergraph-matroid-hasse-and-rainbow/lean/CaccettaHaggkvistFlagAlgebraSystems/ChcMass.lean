import CaccettaHaggkvistFlagAlgebraSystems.ChcPair
import CaccettaHaggkvistFlagAlgebraSystems.ChcGram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type}

def total (s : Finset V) (g : V → V → V → V → ℤ) : ℤ :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, ∑ w ∈ s, g x y z w

noncomputable def value (A : V → V → Prop) (x y z w : V) : ℤ :=
  score (mark A x y) (mark A x z) (mark A x w) (mark A y z) (mark A y w) (mark A z w)

theorem total_nonneg {A : V → V → Prop} {s : Finset V}
    (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical num den A s) :
    0 ≤ total s (value A) := by
  refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
  simp only [value, score, Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun z _ => degree_nonneg hc.2.1 hx y z)
    (Finset.sum_nonneg fun z _ => triple_nonneg ho ht hc hx y z))
    (pair_nonneg ho ht hc.2.1 hy)) (gram_nonneg s A x y)

theorem total_neg {s : Finset V} {g : V → V → V → V → ℤ}
    (hs : s.Nonempty) (h : ∀ x y z w, g x y z w < 0) : total s g < 0 := by
  have step (f : V → ℤ) (hf : ∀ i, f i < 0) : ∑ i ∈ s, f i < 0 := by
    have ht := Finset.sum_lt_sum_of_nonempty (f := f) (g := fun _ => (0 : ℤ))
      hs (fun i _ => hf i)
    simpa using ht
  exact step _ fun x => step _ fun y => step _ fun z => step _ (h x y z)

theorem swapFirst (s : Finset V) (g : V → V → V → V → ℤ) :
    total s (fun x y z w => g y x z w) = total s g := by
  unfold total
  rw [Finset.sum_comm]

theorem swapMiddle (s : Finset V) (g : V → V → V → V → ℤ) :
    total s (fun x y z w => g x z y w) = total s g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

theorem swapLast (s : Finset V) (g : V → V → V → V → ℤ) :
    total s (fun x y z w => g x y w z) = total s g := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

end Chc
