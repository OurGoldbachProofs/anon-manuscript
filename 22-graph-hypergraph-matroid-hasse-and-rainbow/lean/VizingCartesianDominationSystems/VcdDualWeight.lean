import VizingCartesianDominationSystems.VcdSplitPacking
import VizingCartesianDominationSystems.VcdCapacityTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem swap_integer (G : SimpleGraph V) (a b : V → ℕ) :
    (∑ x, a x * ∑ y ∈ ball G x, b y) = ∑ y, b y * ∑ x ∈ ball G y, a x := by
  classical
  simp only [ball,traceNear,select,Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Near G y x
  · simp [h,turn G h,mul_comm]
  · simp [h,mt (turn G) h]

theorem hou_lu (hd : Dominates (G.boxProd H) D) {P : Finset V} (hp : Pack G P)
    {k : ℕ} (w : W → ℕ) (hw : ∀ y, ∑ t ∈ ball H y, w t ≤ k) :
    k * (P.card * gamma H) + (gamma G - P.card) * (∑ y, w y) ≤ k * D.card := by
  obtain ⟨E,he,hy⟩ := hou_lu_split hd hp
  have hi : (gamma G - P.card) * (∑ y, w y) ≤ k * E.card := by
    calc
      _ ≤ ∑ y, w y * (∑ t ∈ ball H y, loadAt (flipSet E) t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr (hy y))
      _ = _ := swap_integer H w (loadAt (flipSet E))
      _ ≤ ∑ y, loadAt (flipSet E) y * k :=
        Finset.sum_le_sum fun y _ => Nat.mul_le_mul_left _ (hw y)
      _ = _ := by rw [← Finset.sum_mul,total_load,flip_card,mul_comm]
  linarith only [hi,Nat.mul_le_mul_left k he]

theorem steiner_cross (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * (rho G * gamma H) + (gamma G - rho G) * twoMass H ≤ 2 * gamma (G.boxProd H) := by
  obtain ⟨D,hD,hd⟩ := minimumSet (G.boxProd H)
  obtain ⟨P,hp,hh⟩ := maximumPack G
  rw [← hD,← hh]
  exact hou_lu hd hp _ (best_two H).choose_spec.1

end VizingCartesianDominationSystems
