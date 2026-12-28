import Mathlib.Algebra.Order.BigOperators.Group.Finset
import VizingCartesianDominationSystems.VcdPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem count_hits (S : Finset V) (x : V) :
    Hits G S x ↔ (traceNear G S x).Nonempty := by
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, selected.mpr ⟨hy,hx⟩⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, selected.mp hy⟩

theorem count_incidence (P : Finset V) (f : V → ℕ) :
    (∑ y ∈ P, ∑ x ∈ ball G y, f x) = ∑ x, (traceNear G P x).card * f x := by
  classical
  calc
    _ = ∑ y ∈ P, ∑ x : V, if Near G x y then f x else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp [in_ball, show Near G y x ↔ Near G x y from
        ⟨turn G, turn G⟩]) fun _ _ => rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      exact const_sum (traceNear G P x) (f x)

theorem pack_weight {P : Finset V} (hp : Pack G P) (f : V → ℕ) :
    (∑ y ∈ P, ∑ x ∈ ball G y, f x) = ∑ x ∈ cloud G P, f x := by
  classical
  rw [count_incidence, cloud, select, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := hp x
  by_cases e : Hits G P x
  · have hh := Finset.card_pos.mpr ((count_hits G P x).mp e)
    simp [e, show (traceNear G P x).card = 1 by omega]
  · have hh := mt (count_hits G P x).mpr e
    simp [e, Finset.not_nonempty_iff_eq_empty.mp hh]

theorem limited_le {k : ℕ} {P : Finset V} (hp : Limited G k P) :
    P.card ≤ gamma G * k := by
  obtain ⟨D, hd, hc⟩ := minimumSet G
  calc
    P.card = ∑ _x ∈ P, 1 := by rw [const_sum, Nat.mul_one]
    _ ≤ ∑ x ∈ P, (traceNear G D x).card :=
      Finset.sum_le_sum fun x _ => Finset.card_pos.mpr ((count_hits G D x).mp (hc x))
    _ = ∑ y ∈ D, (traceNear G P y).card := by
      unfold traceNear
      rw [count_swap]
      exact Finset.sum_congr rfl fun y _ => congrArg Finset.card
        (by ext x; simp [selected, show Near G x y ↔ Near G y x from ⟨turn G, turn G⟩])
    _ ≤ ∑ _y ∈ D, k := Finset.sum_le_sum fun y _ => hp y
    _ = _ := by rw [const_sum, hd]

theorem rho_le : rho G ≤ gamma G := by
  obtain ⟨P,hp,he⟩ := maximumPack G
  simpa [he] using limited_le G (k := 1) hp

end VizingCartesianDominationSystems
