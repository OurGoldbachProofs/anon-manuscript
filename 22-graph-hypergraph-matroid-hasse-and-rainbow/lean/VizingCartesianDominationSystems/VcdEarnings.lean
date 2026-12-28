import VizingCartesianDominationSystems.VcdCapCost
import VizingCartesianDominationSystems.VcdCleanRows
import VizingCartesianDominationSystems.VcdCreditUpper

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

noncomputable def paid (H : SimpleGraph W) (D : Finset (V × W)) (y : W) :=
  ∑ x ∈ select Finset.univ (fun x => y ∉ row D x ∧ Covers H (ball H y) (row D x)),
    min (loadAt D x) (gamma H)

theorem income_eq (H : SimpleGraph W) (D : Finset (V × W)) (P : Finset W) :
    income H D P = ∑ y ∈ P, paid H D y := by
  classical
  unfold income credit paid select
  simp only [Finset.card_filter, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by split <;> simp_all

theorem earned (hd : Dominates (G.boxProd H) D) (y : W) :
    3 * gamma G * price H ≤ 3 * D.card + paid H D y +
      (loadAt (flipSet D) y + mass D (ball H y)) * price H := by
  obtain ⟨P,hp,hs,he⟩ := clean_set hd y
  have h := cost_cap hd hp
  have ht : (∑ x ∈ P, min (loadAt D x) (gamma H)) ≤ paid H D y :=
    Finset.sum_le_sum_of_subset fun x hx => selected.mpr ⟨Finset.mem_univ _, hs x hx⟩
  linarith only [h,ht,Nat.mul_le_mul_right (price H) he]

theorem earnings (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * (3 * gamma G * price H) ≤ P.card * (3 * D.card) + income H D P +
      (mass D P + mass D (cloud H P)) * price H := by
  have h := Finset.sum_le_sum (s := P) fun y _ => earned hd y
  rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum, ← income_eq,
    ← Finset.sum_mul, Finset.sum_add_distrib, packed_mass hp] at h
  exact h

end VizingCartesianDominationSystems
