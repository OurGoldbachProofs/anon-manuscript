import TwistCompatibility.Elliptic.Padic.Hilbert
import TwistCompatibility.Genus2.Family.Global

noncomputable section
namespace TwistCompatibility.Genus2.Family.PadicH
open Elliptic.Odd
open Elliptic.Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {h l x : ℚ_[p]} {A D : Bool → SC}

/-- Two pairs, ordered from the roots ±1 to the roots ±h. -/
def s (p : ℕ) [Fact p.Prime] (i : Bool) : ℚ_[p] := if i then 1 else -1
def w (h : ℚ_[p]) (i : Bool) := s p i * (h-1)
def total (A D : Bool → SC) := (A false+D false)+(A true+D true)

/-- The zero-root component is fixed by the product relation. -/
def row (A D : Bool → SC) : Fiber 2 :=
  ![![(D false).1,(A false).1,(total A D).1,(A true).1],
    ![(D false).2,(A false).2,(total A D).2,(A true).2]]

def rhs (h l x : ℚ_[p]) := l*x*(x^2-1)*(x^2-h^2)

def Factors (h l x : ℚ_[p]) (A D : Bool → SC) : Prop :=
  (x ≠ 0 → total A D = cl l + cl x) ∧
  (∀ i, x ≠ s p i → A i = cl l + cl (x-s p i)) ∧
  (∀ i, x ≠ s p i*h → D i = cl l + cl (x-s p i*h))

def rows (h l : ℚ_[p]) : Set (Fiber 2) :=
  {v | ∃ (x y : ℚ_[p]) (A D : Bool → SC),
    y^2 = rhs h l x ∧ Factors h l x A D ∧ v = row A D}

def image (h l : ℚ_[p]) := Submodule.span 𝔽 (rows h l)

structure Collision (h l : ℚ_[p]) : Prop where
  odd : p ≠ 2
  gap : h ≠ 1
  close : ‖h-1‖ < 1
  unit : ‖l‖ = 1
  minus : cl (-1 : ℚ_[p]) = (0,1)

theorem s_norm (p : ℕ) [Fact p.Prime] (i : Bool) : ‖s p i‖ = 1 := by cases i <;> simp [s]

theorem s_neg (p : ℕ) [Fact p.Prime] (i : Bool) : s p (!i) = -s p i := by cases i <;> simp [s]

theorem gap_norm (h : ℚ_[p]) (i : Bool) : ‖w h i‖ = ‖h-1‖ := by
  rw [w,norm_mul,s_norm,one_mul]

theorem gap_ne (B : Collision h l) (i : Bool) : w h i ≠ 0 :=
  mul_ne_zero (nonzero_norm (s_norm p i)) (sub_ne_zero.mpr B.gap)

theorem near_norm {u : ℚ_[p]} (hu : ‖u‖ = 1) (hx : ‖x-u‖ < 1) : ‖x‖ = 1 := by
  have he := norm_dom (x := u) (y := u-x) (by rwa [norm_sub_rev,hu])
  rwa [sub_sub_cancel,hu] at he

theorem near_class (hp : p ≠ 2) {u : ℚ_[p]} (hu : ‖u‖ = 1) (hx : ‖x-u‖ < 1) :
    cl x = cl u := by
  have he := dominates hp (x := u) (y := u-x) (by rwa [norm_sub_rev,hu])
  rwa [sub_sub_cancel] at he

theorem two_norm (hp : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have h2 : ¬p ∣ 2 := fun hd => hp ((Nat.prime_dvd_prime_iff_eq
    (Fact.out : p.Prime) Nat.prime_two).mp hd)
  simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h2)

theorem away (B : Collision h l) (i : Bool) (hx : ‖x-s p i‖ < 1) :
    ‖x-s p (!i)‖ = 1 ∧ cl (x-s p (!i)) = cl (2*s p i) := by
  have hu : ‖2*s p i‖ = 1 := by rw [norm_mul,two_norm B.odd,s_norm,one_mul]
  have he : ‖x-s p (!i)-2*s p i‖ < 1 := by
    rw [s_neg,show x- -s p i-2*s p i = x-s p i by ring]
    exact hx
  exact ⟨near_norm hu he,near_class B.odd hu he⟩

theorem product_eq (h l x : ℚ_[p]) :
    rhs h l x = l*x*((x-s p false)*(x-s p false*h))*((x-s p true)*(x-s p true*h)) := by
  simp only [rhs,s,↓reduceIte,Bool.false_eq_true]
  ring

theorem lift (B : Collision h l) (t : Factors h l x A D) : ∃ y, y^2 = rhs h l x := by
  simp_rw [eq_comm (a := _^2)]
  rw [← isSquare_iff_exists_sq]
  by_cases hz : rhs h l x = 0
  · rw [hz]; exact IsSquare.zero
  apply (square_iff B.odd hz).mpr
  rw [product_eq] at hz ⊢
  have h0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h2 := right_ne_zero_of_mul hz
  have ht := t.1 (right_ne_zero_of_mul h0)
  rw [total,t.2.1 _ (sub_ne_zero.mp (left_ne_zero_of_mul h1)),
    t.2.2 _ (sub_ne_zero.mp (right_ne_zero_of_mul h1)),
    t.2.1 _ (sub_ne_zero.mp (left_ne_zero_of_mul h2)),
    t.2.2 _ (sub_ne_zero.mp (right_ne_zero_of_mul h2))] at ht
  rw [cl_mul (left_ne_zero_of_mul hz) h2,cl_mul h0 h1,
    cl_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
    cl_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1),
    cl_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)]
  have cancel (a b c : SC) : a+b+(a+c) = b+c := by rw [← add_assoc,cancel_pair]
  rw [cancel,cancel] at ht
  rw [add_assoc,ht,twice]

theorem of_factors (B : Collision h l) (t : Factors h l x A D) : row A D ∈ image h l := by
  obtain ⟨y,hy⟩ := lift B t
  exact Submodule.subset_span (show row A D ∈ rows h l from ⟨x,y,A,D,hy,t,rfl⟩)

end TwistCompatibility.Genus2.Family.PadicH
