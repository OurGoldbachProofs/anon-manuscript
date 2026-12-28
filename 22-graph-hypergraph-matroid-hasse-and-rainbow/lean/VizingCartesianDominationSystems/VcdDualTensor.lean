import VizingCartesianDominationSystems.VcdWeakDual
import VizingCartesianDominationSystems.VcdLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

theorem dual_tensor {u : V → ℝ} {v : W → ℝ} (hu : Dual G u) (hv : Dual H v) :
    Dual (G.boxProd H) (fun p => u p.1 * v p.2) := by
  refine ⟨fun z => mul_nonneg (hu.1 _) (hv.1 _),?_⟩
  rintro ⟨x,y⟩
  have hsub : ball (G.boxProd H) (x,y) ⊆ (ball G x) ×ˢ (ball H y) := by
    rintro ⟨a,b⟩ he
    rw [Finset.mem_product, in_ball, in_ball]
    rcases (product_near G H).mp ((in_ball _).mp he) with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨h,near_self H _⟩
    · exact ⟨near_self G _,h⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => mul_nonneg (hu.1 _) (hv.1 _))).trans ?_
  simp only [Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]
  exact (mul_le_mul (hu.2 x) (hv.2 y) (Finset.sum_nonneg fun t _ => hv.1 t)
    zero_le_one).trans (by norm_num)

theorem tensor_estimate {u : V → ℝ} {v : W → ℝ} (hu : Dual G u) (hv : Dual H v) :
    (∑ x, u x) * (∑ y, v y) ≤ fractional (G.boxProd H) := by
  have h := weak _ (dual_tensor G H hu hv)
  simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul] using h

end VizingCartesianDominationSystems
