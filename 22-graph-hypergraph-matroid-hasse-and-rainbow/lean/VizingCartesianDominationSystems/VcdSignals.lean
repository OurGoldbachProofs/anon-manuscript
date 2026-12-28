import VizingCartesianDominationSystems.VcdSparse
import VizingCartesianDominationSystems.VcdBilling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {W : Type*} [Fintype W] (H : SimpleGraph W)

noncomputable def bit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]

theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

theorem sum_bit (p : W → Prop) :
    ∑ x, bit (p x) = (select Finset.univ p).card := by
  classical
  simp only [bit,select,Finset.card_filter]

def Sees (p : W → Prop) (x : W) := ∃ y, Near H x y ∧ p y

theorem signal_cost {p : W → Prop} (h : ∀ x, Sees H p x) : gamma H ≤ ∑ x, bit (p x) := by
  rw [sum_bit]
  apply gamma_le
  intro x
  obtain ⟨y,hy,hp⟩ := h x
  exact ⟨y,selected.mpr ⟨Finset.mem_univ _,hp⟩,hy⟩

omit [Fintype W] in
theorem signal_self {p : W → Prop} {x : W} (hp : p x) : Sees H p x :=
  ⟨x,near_self H x,hp⟩

theorem cost_two {p q : W → Prop} (n : W → ℕ)
    (hp : ∀ x, Sees H p x) (hq : ∀ x, Sees H q x)
    (hc : ∀ x, bit (p x) + bit (q x) ≤ n x) :
    2 * gamma H ≤ ∑ x, n x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hc x
  rw [Finset.sum_add_distrib] at h
  have := signal_cost H hp
  have := signal_cost H hq
  omega

end VizingCartesianDominationSystems
