import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

/-- The two row equations agree on the integer carried by the edge. -/
theorem compatible_cross {s t h k m n q r j : Int}
    (first : s*h-t*k=q*j) (second : s*m-t*n=r*j) :
    s*(h*r-m*q)=t*(k*r-n*q) := by
  grind

theorem opposite_divides {s t l v i j : Int}
    (bez : i*s+j*t=1) (cross : s*l=t*v) : t ∣ l := by
  refine ⟨i*v+j*l, ?_⟩
  grind

theorem disjoint_prime_product {s t l a b i j : Int}
    (ha : l=s*a) (hb : l=t*b) (bez : i*s+j*t=1) : s*t ∣ l := by
  refine ⟨i*b+j*a, ?_⟩
  grind

theorem bounded_multiple {d p : Int} (lo : -p < d) (hi : d < p)
    (pos : 0 < p) (dv : p ∣ d) : d=0 := by
  obtain ⟨a,ha⟩ := dv
  rcases Int.lt_trichotomy a 0 with h|h|h
  · have hh := Int.mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (show 0 ≤ p by omega)
    rw [Int.mul_neg_one] at hh
    omega
  · rw [ha,h,Int.mul_zero]
  · have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (show 0 ≤ p by omega)
    rw [Int.mul_one] at hh
    omega

/-- Simultaneous slopes for the same prime determine the same residue. -/
theorem common_root_residue {s u t h q j k a b i l : Int}
    (eq₁ : s*h-q*j=t*a) (eq₂ : u*h-q*k=t*b) (bez : i*q+l*t=1) :
    t ∣ u*j-s*k := by
  refine ⟨i*(s*b-u*a)+l*(u*j-s*k),?_⟩
  grind

theorem primitive_denominator {q r h k i j : Int}
    (primitive : i*h+j*q=1) (aligned : h*r=k*q) : q ∣ r := by
  refine ⟨i*k+j*r, ?_⟩
  grind

theorem cube_difference {s q r j a b h k : Int}
    (left : h+q*j=s*a) (right : k+r*j=s*b) : s ∣ h*r-k*q := by
  refine ⟨a*r-b*q, ?_⟩
  grind

theorem three_moduli {s t u m i j k l : Int}
    (hs : s ∣ m) (ht : t ∣ m) (hu : u ∣ m)
    (first : i*s+j*t=1) (second : k*(s*t)+l*u=1)
    (positive : 0 < s*t*u) (lo : -(s*t*u) < m) (hi : m < s*t*u) : m=0 := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  obtain ⟨c,hc⟩ := hu
  obtain ⟨d,hd⟩ := disjoint_prime_product ha hb first
  exact bounded_multiple lo hi positive (disjoint_prime_product hd hc second)

theorem paired_divisibility {s t p u q r h k v w i j l n : Int}
    (one : s*(h*r-k*q)=t*v) (two : p*(h*r-k*q)=u*w)
    (unit₁ : i*s+j*t=1) (unit₂ : l*p+n*u=1) :
    t ∣ h*r-k*q ∧ u ∣ h*r-k*q := by
  exact ⟨opposite_divides unit₁ one, opposite_divides unit₂ two⟩

#print axioms compatible_cross
#print axioms opposite_divides
#print axioms disjoint_prime_product
#print axioms bounded_multiple
#print axioms common_root_residue
#print axioms primitive_denominator
#print axioms cube_difference
#print axioms three_moduli
#print axioms paired_divisibility
end PrimeCellGeometry
