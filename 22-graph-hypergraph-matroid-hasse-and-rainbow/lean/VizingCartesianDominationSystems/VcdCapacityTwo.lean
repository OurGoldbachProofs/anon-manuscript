import VizingCartesianDominationSystems.VcdSignals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def TwoLoad (w : V → ℕ) : Prop := ∀ x, (∑ y ∈ ball G x, w y) ≤ 2

theorem two_limit {w : V → ℕ} (h : TwoLoad G w) : ∑ y, w y ≤ 2 * gamma G := by
  obtain ⟨D,hd,hc⟩ := minimumSet G
  calc
    _ ≤ ∑ x, (traceNear G D x).card * w x := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hu := Finset.card_pos.mpr ((count_hits G D x).mp (hc x))
      exact Nat.le_mul_of_pos_left _ hu
    _ = ∑ y ∈ D, ∑ x ∈ ball G y, w x := (count_incidence G D w).symm
    _ ≤ ∑ _y ∈ D, 2 := Finset.sum_le_sum fun y _ => h y
    _ = _ := by rw [const_sum,hd,Nat.mul_comm]

theorem best_two : ∃ w, TwoLoad G w ∧ ∀ v, TwoLoad G v → ∑ x, v x ≤ ∑ x, w x := by
  let F := select (Finset.range (2 * gamma G + 1)) fun n => ∃ w, TwoLoad G w ∧ ∑ x, w x = n
  have he : 0 ∈ F := selected.mpr ⟨Finset.mem_range.mpr (by omega),
    fun _ => 0,fun x => by simp,by simp⟩
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image F id ⟨_,he⟩
  obtain ⟨w,hw,eq⟩ := (selected.mp hn).2
  refine ⟨w,hw,fun v hv => ?_⟩
  rw [eq]
  exact hm _ (selected.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (two_limit G hv)),v,hv,rfl⟩)

noncomputable def twoMass := ∑ x, (best_two G).choose x

theorem two_max {w : V → ℕ} (h : TwoLoad G w) : ∑ x, w x ≤ twoMass G :=
  (best_two G).choose_spec.2 _ h

theorem two_bound : twoMass G ≤ 2 * gamma G := two_limit G (best_two G).choose_spec.1

theorem bit_ball (S : Finset V) (x : V) :
    ∑ y ∈ ball G x, bit (y ∈ S) = (traceNear G S x).card := by
  classical
  have he : select (ball G x) (· ∈ S) = traceNear G S x := by
    ext; simp [selected, in_ball, traceNear, and_comm]
  rw [← he]
  simp only [bit,select,Finset.card_filter]

theorem bit_total (S : Finset V) : ∑ y, bit (y ∈ S) = S.card := by
  rw [sum_bit]
  exact congrArg Finset.card (by ext; simp [selected])

end VizingCartesianDominationSystems
