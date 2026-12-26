import GrowingEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

namespace CriticalEuler
open Std Lean.Grind

/-- A block of b places of weights 1,...,b admits every integer sum
    from the smallest to the largest sum of k distinct weights. -/
theorem block_construction (b k u : Nat) (hk : k ≤ b) (hu : u ≤ k*(b-k)) :
    ∃ q r : Nat, u=k*q+r ∧ r ≤ k ∧ q ≤ b-k ∧ (0 < r → q < b-k) := by
  by_cases h : k = 0
  · subst k
    simp at hu
    exact ⟨0,0,by simp [hu]⟩
  have p : 0 < k := by omega
  refine ⟨u/k,u%k,?_,by have := Nat.mod_lt u p; omega,?_,?_⟩
  · exact (Nat.div_add_mod u k).symm
  · exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_div_le u k) hu) p
  · intro r
    have H : k*(u/k) < k*(b-k) := by have := Nat.div_add_mod u k; omega
    apply Nat.lt_of_not_ge
    intro hl
    exact (Nat.not_le_of_lt H) (Nat.mul_le_mul_left k hl)

theorem rounding (k q r i : Nat) :
    (i+1+q+(if k-r ≤ i then 1 else 0)) <
    (i+2+q+(if k-r ≤ i+1 then 1 else 0)) := by split <;> split <;> omega

theorem block_end (b k q r : Nat) (hk : k ≤ b) (hq : q ≤ b-k)
    (hr : 0 < r → q < b-k) : k+q+(if 0 < r then 1 else 0) ≤ b := by
  split <;> omega

theorem alias_cases (d N k up down r u : Nat)
    (h : (r-u)*N ≤ k+up) (m : 2*d ≤ N)
    (range : k ≤ 3*d ∧ 4*(up+down) < d) :
    r ≤ 2*u ∨ (u=0 ∧ r=1) := by
  by_cases t : r-u ≤ 1
  · omega
  have := Nat.mul_le_mul_right N (show 2 ≤ r-u by omega)
  omega

theorem crossing (a K u s N k v d : Nat)
    (h : N+s+v ≤ k+a+u) (len : 2*d+K ≤ N) :
    K-a+s ≤ k-2*d+u+(a-K) := by omega

theorem degree_width (a K : Nat) (ha : a ≤ K) (ne : 1 ≤ a) :
    K ≤ a*(1+(K-a)) := by
  have := Nat.mul_le_mul_right (K-a) ne
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem right_boundary (m s f j u : Nat)
    (near : f < m+s) (later : j ≤ f+u)
    (outside : m ≤ j) : j-m < s+u := by omega

theorem reverse_count (m h j r : Nat) (hit : m ≤ r+j)
    (target : r+j < m+h) (h0 : j ≤ m) :
    m-j ≤ r ∧ r < m-j+h := by omega

theorem box_position (j K D : Nat) (low : j ≤ K)
    (small : D ≤ K-j+1) : j+D ≤ K+1 := by omega

theorem matched_weight (M n L d : Nat)
    (length : M*(2*n+L)<d) (l : n ≤ L) :
    M*(n+n) < d ∧ M*L < d ∧ M*n < d := by
  have a := Nat.mul_le_mul_left M (show n+n ≤ 2*n+L by omega)
  have b := Nat.mul_le_mul_left M (show L ≤ 2*n+L by omega)
  have c := Nat.mul_le_mul_left M l
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem upper_product (x y X Y : R) (h : 0 ≤ x ∧ x ≤ X) (g : 0 ≤ y ∧ y ≤ Y) :
    x*y ≤ X*Y := by
  have := OrderedRing.mul_nonneg h.1 (show 0 ≤ Y-y by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ X-x by grind) (show 0 ≤ Y by grind)
  grind

theorem product_error (x y X Y r s : R) (h : 0 ≤ x ∧ x ≤ X ∧ X-x ≤ r)
    (g : 0 ≤ y ∧ y ≤ Y ∧ Y-y ≤ s) :
    X*Y-x*y ≤ r*Y+s*X := by
  have := OrderedRing.mul_nonneg (show 0 ≤ r-X+x by grind) (show 0 ≤ Y by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ s-Y+y by grind) (show 0 ≤ X by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ X-x by grind) (show 0 ≤ Y-y by grind)
  grind

theorem tilt {A : Type} [CommRing A] (x y a b j : A) :
    (x-a)^2+(y-b)^2 + (2*(a*x+b*y)-a^2-b^2) = x^2+y^2 ∧
    (x-a)*j+(y-b)*j=(x+y-a-b)*j := by grind

theorem absorb (D V s a : R) (slack : D+s ≤ V+2*a)
    (bound : 0 ≤ a) : 8*a+2*V ≥ D+s+V := by grind

theorem near_count (n p k : R) (pn : 0 ≤ p ∧ p ≤ 1)
    (pk : 0 ≤ k ∧ k ≤ 1) (h : n ≤ 1-p-k) : n ≤ (1-p)*(1-k) := by
  have := OrderedRing.mul_nonneg pn.1 pk.1
  grind

theorem critical : (1:Rat)/3 < 1/2 ∧ (1:Rat)/2 < 1 ∧
    (1:Rat)/2 < 2/3 ∧ (2:Rat)/3 < 1 := by decide +kernel

/-- A multiplier invisible to the prescribed evaluations need not be
    invisible to all the coefficients of an Euler product. -/
theorem sign_change {A : Type} [CommRing A] (u v : A)
    (tr : v= -1) (nonzero : u+u ≠ 0) : u*v ≠ u := by grind

theorem value_transport {A : Type} [CommRing A] (a b u v : A)
    (eq : a=b) (val : u=v) : a*u=b*v := by grind

theorem fourth_obstruction (M Z : R) (p : 0 ≤ M ∧ M ≤ 2*Z) : M^4 ≤ 16*Z^4 := by
  have a := upper_product M M (2*Z) (2*Z) p p
  have b := upper_product (M*M) (M*M) (2*Z*(2*Z)) (2*Z*(2*Z))
    ⟨OrderedRing.mul_nonneg p.1 p.1,a⟩ ⟨OrderedRing.mul_nonneg p.1 p.1,a⟩
  grind

end CriticalEuler
