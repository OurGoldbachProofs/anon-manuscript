module
public import SparseProgressionsJ4.Defs
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4

def orient (Q H p : ℤ) : Prop :=
  p % Q < (H-p) % Q ∨ (p % Q = (H-p) % Q ∧ H < 2*p)

theorem opposite {Q H p q d L : ℤ} (hQ : 0 < Q) (hd : |d| ≤ L)
    (he : p+q = H+Q*d) (hp : p % Q = q % Q → 2*Q*L < |2*p-H|)
    (hq : p % Q = q % Q → 2*Q*L < |2*q-H|) :
    orient Q H p ↔ ¬orient Q H q := by
  have eq1 : (H-p)%Q = q%Q := by
    rw [show H-p = q+(-d)*Q by linarith, Int.add_mul_emod_self_right]
  have eq2 : (H-q)%Q = p%Q := by
    rw [show H-q = p+(-d)*Q by linarith, Int.add_mul_emod_self_right]
  rw [orient, orient, eq1, eq2]
  have hb := mul_le_mul_of_nonneg_left hd hQ.le
  rw [← abs_of_pos hQ, ← abs_mul] at hb
  rw [abs_of_pos hQ] at hb
  by_cases hh : p%Q = q%Q
  · specialize hp hh
    specialize hq hh
    rw [abs_le] at hb
    rw [lt_abs] at hp hq
    rw [hh]
    simp only [lt_self_iff_false, false_or, true_and]
    constructor <;> intro h <;> push Not at * <;> rcases hp with hp|hp <;>
      rcases hq with hq|hq <;> nlinarith
  · omega

noncomputable def weight (Q H : ℤ) (color : ℤ → Prop) (p : ℤ) : ℕ := by
  classical
  exact if orient Q H p ↔ color (min (p%Q) ((H-p)%Q)) then 2 else 0

theorem erase {Q H p q d L : ℤ} (color : ℤ → Prop) (hQ : 0 < Q) (hd : |d| ≤ L)
    (he : p+q = H+Q*d) (hp : p % Q = q % Q → 2*Q*L < |2*p-H|)
    (hq : p % Q = q % Q → 2*Q*L < |2*q-H|) :
    weight Q H color p + weight Q H color q = 2 ∧
    weight Q H color p * weight Q H color q = 0 := by
  have ho := opposite hQ hd he hp hq
  have e : min (p%Q) ((H-p)%Q) = min (q%Q) ((H-q)%Q) := by
    rw [show H-p = q+(-d)*Q by linarith, show H-q = p+(-d)*Q by linarith,
      Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, min_comm]
  unfold weight
  rw [e]
  split_ifs <;> first | decide | tauto

theorem majority {k : ℕ} (A B : Finset (Fin (2*k))) (h : (A ∩ B).card ≤ 1) :
    (if k < A.card then 1 else 0 : ℕ) * (if k < B.card then 1 else 0) = 0 := by
  have hb := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hb
  have := Finset.card_inter_add_card_union A B
  split_ifs <;> first | rfl | omega

end SparseProgressionsJ4
