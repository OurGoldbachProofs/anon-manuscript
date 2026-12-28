import GracefulTreeLabelingAndDecompositions.GtlIncidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def lowerEnd (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => min (f x) (f y),fun _ _ => min_comm _ _⟩

theorem ends_identity (f : V → ℕ) (e : Sym2 V) :
    ends f e = weight f e + 2 * lowerEnd f e := by
  induction e using Sym2.ind with
  | _ x y =>
    change f x + f y = gap (f x) (f y) + 2 * min (f x) (f y)
    unfold gap
    omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem sum_lengths_even (f : V → ℕ) (ev : ∀ x, Even (G.degree x)) :
    Even (∑ e ∈ G.edgeFinset, weight f e) := by
  have t : 2 ∣ ∑ e ∈ G.edgeFinset, ends f e := by
    rw [degree_ends_sum]
    exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (even_iff_two_dvd.mp (ev x)) _
  simp_rw [ends_identity,Finset.sum_add_distrib,← Finset.mul_sum] at t
  rw [even_iff_two_dvd]
  omega

end GracefulTreeLabelingAndDecompositions
