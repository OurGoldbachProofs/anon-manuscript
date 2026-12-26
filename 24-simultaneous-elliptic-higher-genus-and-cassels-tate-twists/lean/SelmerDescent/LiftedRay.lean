import SelmerDescent.RayFilter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.LiftedRay

variable {H A : Type} [Group H] [AddCommGroup A]

/-- The first commutator with a letter, before passing to the smaller group. -/
def diff (σ : H →* H) (h : H) := σ h * h⁻¹

lemma prod_diff (σ : H →* H) (x y : H) :
    diff σ (x*y) = diff σ x * (x * diff σ y * x⁻¹) := by
  simp only [diff,map_mul,mul_inv_rev]
  group

/-- A character on the smaller subgroup, written on the ambient group
with its laws restricted to that subgroup. -/
structure Character (K : Subgroup H) (A : Type) [AddCommGroup A] where
  val : H → A
  add : ∀ a ∈ K, ∀ b ∈ K, val (a*b) = val a + val b

variable {K : Subgroup H} (χ : Character K A)

lemma conjugate (h x : H) (hh : h ∈ K) (hx : x ∈ K) :
    χ.val (h*x*h⁻¹) = χ.val x := by
  have h0 := χ.add 1 K.one_mem 1 K.one_mem
  simp at h0
  have e := χ.add h hh h⁻¹ (K.inv_mem hh)
  rw [mul_inv_cancel,h0] at e
  rw [χ.add _ (K.mul_mem hh hx) _ (K.inv_mem hh),χ.add _ hh _ hx,
    add_right_comm,← e,zero_add]

/-- One extra representative suffices when H/K has order two.
The restricted character is the norm after four more differences. -/
theorem one_lift (σ : H →* H) (inside : ∀ h, diff σ h ∈ K)
    (x : H) (cover : ∀ h : H, h ∈ K ∨ h*x⁻¹ ∈ K)
    (small : ∀ k ∈ K, χ.val (diff σ k) = 0)
    (extra : χ.val (diff σ x) = 0) (h : H) : χ.val (diff σ h) = 0 := by
  rcases cover h with a|a
  · exact small _ a
  have k := inside x
  have u := K.mul_mem (K.mul_mem a k) (K.inv_mem a)
  have eq : χ.val (diff σ (h*x⁻¹*x)) = 0 := by
    rw [prod_diff,χ.add _ (inside _) _ u,conjugate χ _ _ a k,small _ a,extra,zero_add]
  simpa using eq

/-- Computing the final four letters on any representative modulo
a first difference gives the same answer if all five-letter values vanish. -/
theorem lift_choice (φ : A →+ A) (T : A →+ A) (w : List (A →+ A))
    (kill : ∀ a, RayFilter.words φ (w ++ [T]) a = 0)
    (x y a : A) (he : x-y = T a - a) :
    RayFilter.words φ w x = RayFilter.words φ w y := by
  apply sub_eq_zero.mp
  rw [← map_sub,he,map_sub,← RayFilter.append_last,kill]

variable {R : Type} [CommRing R]

def normStep (b t : R) := t + b * t ^ 2

lemma correction (b t e : R) :
    normStep b (t + e) - (normStep b t + e) = b * e * (2*t + e) := by
  unfold normStep
  ring

lemma quadratic_norm (u v t : R) (h : u+v = 1) :
    (1+t*u)*(1+t*v) = 1 + normStep (u*v) t := by
  unfold normStep
  linear_combination t*h

end SelmerDescent.LiftedRay
