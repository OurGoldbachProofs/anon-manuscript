import Mathlib.Algebra.BigOperators.Ring.Finset
import VizingCartesianDominationSystems.VcdReplace
import VizingCartesianDominationSystems.VcdPairBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem bill {k b : ℕ} (ht : Tariff G k b) {U Q : Finset W} {f : W → W}
    (ha : Assignment H U Q f) (D : Finset (V × W)) :
    Q.card * (k * gamma G) ≤ k * mass D U + (∑ x, missingCount U Q G D f x) + Q.card * b := by
  have h : (∑ _z ∈ Q, k * gamma G) ≤
      ∑ z ∈ Q, (k * mass D (cell U f z) + (missed G (project D (cell U f z))).card + b) := by
    refine Finset.sum_le_sum fun z _ => (tariff_bill G ht (project D (cell U f z))).trans ?_
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k (project_size D _)) le_rfl) le_rfl
  rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cells H ha, const_sum] at h
  rw [sum_missing]
  exact h

theorem outside_total (D : Finset (V × W)) (P : Finset W) :
    mass D P + (∑ x, (outside (row D x) P).card) = D.card := by
  rw [mass_rows, ← Finset.sum_add_distrib, ← total_load D]
  exact Finset.sum_congr rfl fun x _ => split_card (row D x) (· ∈ P)

theorem left_count {k b : ℕ} (ht : Tariff G k b) (hd : Dominates (G.boxProd H) D)
    (P : Finset W) :
    cost H (missed H P) * (k * gamma G) + mass D P ≤
      k * mass D (missed H P) + D.card + cost H (missed H P) * b := by
  obtain ⟨Q,hq,hc⟩ := optimal H (missed H P)
  obtain ⟨f,ha⟩ := assign H _ _ hc
  have h := bill ht ha D
  rw [hq] at h
  have hi := Finset.sum_le_sum (s := Finset.univ) fun x _ => replace_local hd ha hq x
  have hj := outside_total D P
  omega

theorem global_count {k b : ℕ} (ht : Tariff G k b) (hd : Dominates (G.boxProd H) D) :
    gamma H * (k * gamma G) ≤ (k+1) * D.card + gamma H * b := by
  have h := left_count ht hd ∅
  have he : missed H ∅ = Finset.univ := by ext; simp [in_missed, Hits]
  rw [he, mass_all] at h
  change cost H Finset.univ * _ ≤ _ + cost H Finset.univ * _
  rw [Nat.add_mul, one_mul]
  omega

end VizingCartesianDominationSystems
