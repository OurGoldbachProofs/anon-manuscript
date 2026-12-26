import TwistCompatibility.Elliptic.SharpCounts.EqWeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable [CharP K 2]
def cross (G : Matrix (Fin n) (Fin n) K) (x y : Col K n) : Col K n := fun i =>
  x i * (G *ᵥ y) i + y i * (G *ᵥ x) i + x i * y i

def Shape (p : Col K n → Col K n → Col K n) (G : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y z, p x (y+z) = p x y + (p 0 z - p 0 0) + cross G x z

omit [CharP K 2] in
theorem weighted (G : Matrix (Fin n) (Fin n) K) (x y t : Col K n) :
    t ⬝ᵥ cross G x y = y ⬝ᵥ (phase G t *ᵥ x) := by
  rw [phase,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,
    dotProduct_transpose_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  simp only [dotProduct,cross,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal,mulVec_diagonal,mulVec_diagonal]
  ring

variable [Fintype K]
local notation "q" => Fintype.card K

theorem bound_free {p : Col K n → Col K n → Col K n} {G : Matrix (Fin n) (Fin n) K}
    (hp : Shape p G) (hn : n ≤ 3) :
    Nat.card {a : Col K n × Col K n // p a.1 a.2 = 0} ≤ 2^n * q^n := by
  let f (x : Col K n) := p x 0
  let g (y : Col K n) := p 0 y - p 0 0
  have hg (t : Col K n) : ∀ x y, t ⬝ᵥ g (x+y) = t ⬝ᵥ g x + t ⬝ᵥ g y := by
    intro x y
    have hz : cross G 0 y = 0 := by ext; simp [cross]
    simp only [g,hp 0 x y,hz,add_zero,add_sub_right_comm (p 0 x) _ (p 0 0),dotProduct_add]
  have he (x y t : Col K n) :
      χ (t ⬝ᵥ p x y) = χ (y ⬝ᵥ (phase G t *ᵥ x) + t ⬝ᵥ f x + t ⬝ᵥ g y) := by
    have h := hp x 0 y
    rw [zero_add] at h
    rw [h,dotProduct_add,dotProduct_add,weighted,add_comm _ (y ⬝ᵥ _),← add_assoc]
  have eq : (Nat.card {a : Col K n × Col K n // p a.1 a.2 = 0} : ℤ) * (q:ℤ)^n =
      ∑ t, bil (phase G t) (fun x => t ⬝ᵥ f x) (fun y => t ⬝ᵥ g y) := by
    simp only [bil,← he]
    rw [sum_comm,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole,
      Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [orth,Fintype.card_fin]
    split <;> simp
  have h := budget G hn
  have h' := (sum_le_sum (s := univ) fun t _ =>
    (le_abs_self _).trans (bil_bound (phase G t) (fun x => t ⬝ᵥ f x) (fun y => t ⬝ᵥ g y)
      (hg t))).trans h
  rw [← eq] at h'
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity : (0:ℤ) < (q:ℤ)^n)

end TwistCompatibility.Elliptic.SharpCounts
