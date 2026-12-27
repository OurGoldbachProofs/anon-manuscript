import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists.Regular
open Finset

variable {G k : Type} [Group G] [Fintype G] [Field k]

/-- Alternating form from the difference of the two right translations. -/
def form (c : G) (x y : G → k) :=
  ∑ g, (x g * y (g*c) - y g * x (g*c))

theorem alt (c : G) (x : G → k) : form c x x = 0 := by simp [form]

theorem linear (c : G) (x y z : G → k) (a : k) :
    form c (a • x + y) z = a * form c x z + form c y z ∧
    form c x (a • y + z) = a * form c x y + form c x z := by
  constructor <;> simp only [form,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_sum,← sum_add_distrib] <;> apply sum_congr rfl <;> intros <;> ring

theorem invariant (c h : G) (x y : G → k) :
    form c (fun g => x (h*g)) (fun g => y (h*g)) = form c x y := by
  simpa only [form,Equiv.coe_mulLeft,mul_assoc] using Equiv.sum_comp (Equiv.mulLeft h)
    (fun g => x g * y (g*c) - y g * x (g*c))

lemma coefficient (c : G) (x y : G → k) :
    form c x y = ∑ g, y g * (x (g*c⁻¹) - x (g*c)) := by
  simp only [form,mul_sub,sum_sub_distrib]
  congr 1
  simpa only [Equiv.coe_mulRight,mul_inv_cancel_right,mul_comm] using
    Equiv.sum_comp (Equiv.mulRight c) (fun g => y g * x (g*c⁻¹))

theorem radical (c : G) (x : G → k) :
    (∀ y, form c x y = 0) ↔ ∀ g, x (g*c^2) = x g := by
  classical
  constructor
  · intro van g
    have h := van (fun j => if j = g*c then 1 else 0)
    rw [coefficient] at h
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
      mul_inv_cancel_right] at h
    rw [sq,← mul_assoc]
    exact (sub_eq_zero.mp h).symm
  · intro fixed y
    rw [coefficient]
    apply sum_eq_zero
    intro g _
    have h := fixed (g*c⁻¹)
    rw [sq,← mul_assoc,inv_mul_cancel_right] at h
    rw [h,sub_self,mul_zero]

omit [Fintype G] [Field k] in
lemma iterates (d : G) (x : G → k) (fixed : ∀ g, x (g*d) = x g) (g : G) (n : ℕ) :
    x (g*d^n) = x g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,fixed,ih]

theorem odd (c : G) (n : ℕ) (order : c^(2*n+1) = 1) (x : G → k) :
    (∀ y, form c x y = 0) ↔ ∀ g, x (g*c) = x g := by
  rw [radical]
  constructor
  · intro fixed g
    have h := iterates _ _ fixed (g*c) n
    rw [← pow_mul,mul_assoc,← pow_succ',order,mul_one] at h
    exact h.symm
  · intro fixed g
    rw [sq,← mul_assoc,fixed,fixed]

/-- The radical is exactly the pullback of functions on the coset set.
The finite orbit description is also valid in defining characteristic. -/
theorem cosets {T : Type} (c : G) (q : G → T) (s : T → G)
    (rep : ∀ g, ∃ n : ℕ, g = s (q g) * (c^2)^n)
    (stable : ∀ g, q (g*c^2) = q g) (x : G → k) :
    (∀ y, form c x y = 0) ↔ ∃ v : T → k, x = v ∘ q := by
  rw [radical]
  constructor
  · intro fixed
    refine ⟨x ∘ s,funext fun g => ?_⟩
    obtain ⟨n,h⟩ := rep g
    exact (congrArg x h).trans (iterates _ _ fixed _ n)
  · rintro ⟨v,rfl⟩ g
    simp only [Function.comp_apply,stable]

end EquivariantIwasawaTwists.Regular
