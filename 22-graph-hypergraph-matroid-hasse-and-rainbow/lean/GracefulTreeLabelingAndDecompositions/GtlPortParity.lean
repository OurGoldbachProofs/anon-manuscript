import GracefulTreeLabelingAndDecompositions.GtlLengthSum
import GracefulTreeLabelingAndDecompositions.GtlEvenDegree
import GracefulTreeLabelingAndDecompositions.GtlBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem sum_labels [Fintype V] (h : IsGraceful G m f) (c : Fintype.card V = m+1) :
    ∑ x, f x = ∑ i ∈ Finset.range (m+1), i := by
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · exact fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bound x))
  · exact fun _ _ _ _ e => h.inj e
  · intro i p
    obtain ⟨x,t⟩ := hits_all h c (Nat.le_of_lt_succ (Finset.mem_range.mp p))
    exact ⟨x,Finset.mem_univ _,t⟩
  · exact fun _ _ => rfl

-- In a tree whose only even-degree vertex is the exit, the exit label is even.
theorem exit_parity [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h : IsGraceful G m f) (c : Fintype.card V = m+1) (a : V)
    (e : Even (G.degree a)) (o : ∀ x, x ≠ a → Odd (G.degree x)) : Even (f a) := by
  have r : 2 ∣ ∑ x, (G.degree x * f x + f x + if x = a then f x else 0) := by
    apply Finset.dvd_sum
    intro x _
    by_cases p : x = a
    · subst x
      rw [ite_eq_left rfl]
      have := dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) (f a)
      omega
    · obtain ⟨k,t⟩ := o x p
      rw [ite_eq_right p,t,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← degree_ends_sum,sum_labels h c] at r
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at r
  simp_rw [ends_identity,Finset.sum_add_distrib,← Finset.mul_sum,h.sum_lengths] at r
  rw [even_iff_two_dvd]
  omega

end GracefulTreeLabelingAndDecompositions
