import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.RayFilter

variable {V : Type} [AddCommGroup V]
/-- A new letter acts by a difference of pullbacks on characters. -/
def step (s : V →+ V) (χ : V →+ V) : V →+ V := χ.comp s - χ

def words (χ : V →+ V) : List (V →+ V) → V →+ V
  | [] => χ
  | s :: tail => words (step s χ) tail

lemma pullback (χ : V →+ V) (s : V →+ V) (tail : List (V →+ V)) (v : V) :
    words χ (s :: tail) v = words (χ.comp s - χ) tail v := rfl

lemma append_last (χ : V →+ V) (s : V →+ V) (tail : List (V →+ V)) (v : V) :
    words χ (tail ++ [s]) v = words χ tail (s v) - words χ tail v := by
  induction tail generalizing χ with
  | nil => rfl
  | cons a w ih => exact ih (step a χ)

variable {G : Type} [Group G]
/-- Squaring two lifts increases the agreement by one central layer
when each successive central quotient has exponent two. -/
lemma next_square (B : Type) [Group B] (π : G →* B) (x y : G)
    (hc : Commute (π (x*y⁻¹)) (π y)) (hs : π (x*y⁻¹)^2 = 1) :
    π (x^2) = π (y^2) := by
  have e : π x = π (x*y⁻¹) * π y := by rw [← map_mul,inv_mul_cancel_right]
  rw [map_pow,map_pow,e,hc.mul_pow,hs,one_mul]

lemma power_agreement (B : ℕ → Type) [∀ i, Group (B i)]
    (π : ∀ i, G →* B i)
    (hc : ∀ i a b, π i a = π i b →
      Commute (π (i+1) (a*b⁻¹)) (π (i+1) b))
    (hs : ∀ i a b, π i a = π i b → π (i+1) (a*b⁻¹)^2 = 1)
    (x y : G) (he : π 0 x = π 0 y) (n : ℕ) :
    π n (x^(2^n)) = π n (y^(2^n)) := by
  induction n with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ,pow_mul,pow_mul]
    exact next_square _ _ _ _ (hc _ _ _ ih) (hs _ _ _ ih)

/-- Obstruction using the orbit of a single prime. The other choice of
representative in its coset contributes only an inner automorphism. -/
theorem separate {A : Type} [CommGroup A] (U : Subgroup G)
    (χ : U →* A) (x y : U) (R : Set U)
    (covering : ∀ g : G, g * (x:G) * g⁻¹ = (y:G) →
      ∃ z ∈ R, ∃ u : U, y = u*z*u⁻¹)
    (hne : ∀ z ∈ R, χ y ≠ χ z) : ¬ IsConj (x:G) (y:G) := by
  rintro ⟨g,hg⟩
  obtain ⟨z,hz,u,hu⟩ := covering g (by
    change (g:G) * (x:G) = (y:G) * (g:G) at hg
    rw [hg,mul_inv_cancel_right])
  exact hne z hz (by rw [hu,map_mul,map_mul,map_inv,mul_comm (χ u),mul_inv_cancel_right])

end SelmerDescent.RayFilter
