import CartierWindow
import PathEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

namespace MixedIncidence
open Std Lean.Grind SpectralWindow PathEnergy
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {α : Type}

theorem orthogonal_digit {A : Type} [CommRing A] (z : A)
    (h : z*z+z+1=0) : 1+z+z^2=0 := by grind

theorem centered_product (xs : List α) (a b : α → R) :
    2*sm xs (fun i => a i * b i) ≤
    sm xs (fun i => a i*a i)+sm xs (fun i => b i*b i) := by
  rw [← linear, ← (scalar xs (fun i => a i*b i) 2).1]
  apply mono
  intro i
  have h := norm_nonneg (a i-b i, (0:R))
  unfold sq at h
  grind

theorem incidence (xs : List α) (a b k : α → R) (q M P S T U : R)
    (ka : ∀ i, k i ≤ q) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (hq : 0 ≤ q)
    (mix : M ≤ P + sm xs (fun i => k i * (a i*b i)))
    (pa : sm xs (fun i => a i*a i) ≤ S)
    (pb : sm xs (fun i => b i*b i) ≤ T)
    (weight : q*(S+T) ≤ 2*U) :
    M ≤ P+U := by
  have h : sm xs (fun i => k i*(a i*b i)) ≤ q*sm xs (fun i => a i*b i) := by
    rw [← (scalar xs (fun i => a i*b i) q).1]
    apply mono
    intro i
    have hm := ka i
    have p := OrderedRing.mul_nonneg (na i) (nb i)
    have hqk : 0 ≤ q-k i := by grind
    have := OrderedRing.mul_nonneg hqk p
    grind
  have l := centered_product xs a b
  have h' : 0 ≤ S+T-2*sm xs (fun i => a i*b i) := by grind
  have := OrderedRing.mul_nonneg hq h'
  grind

theorem low_support (h i d : Nat) (hi : i ≤ h) (hs : h ≤ i+d) :
    (d-(h-i))*2+d+h+h = 3*d+2*i := by omega

theorem twist_count (i w K : R)
    (bounds : (i ≤ 1 ∧ K ≤ w+2*(w-(1-i))-i) ∨
              (1 ≤ i ∧ K ≤ 3*w+i-2)) : K ≤ i+3*w-2 := by grind

theorem zero_gain (w t l b z P U K : R) (hz : 0 ≤ z)
    (raw : 2*U ≤ K+z-2*b-l-P)
    (mix : 2*U ≤ K-P-l+2*w-t+2*l)
    (cost : z ≤ 2*P) (maxz : z ≤ 2*b) :
    4*U ≤ 2*K-(t-2*w) := by grind

theorem nonzero_gain (w t z P U K : R) (hz : 0 ≤ z)
    (mix : 4*U ≤ 2*(K-P)+2*w-t)
    (cost : z ≤ 2*P) :
    4*U ≤ 2*K-(t-2*w) := by grind

/-- t is the quotient dimension before the F restriction, P is
    the degree already spent on prescribed support in the finite radical. -/
theorem envelope (i w s t b l z P K U : R)
    (len : s=i+w ∧ t=2-i ∧ 1 ≤ s ∧ 0 ≤ w ∧ s+w ≤ 2)
    (depth : 0 ≤ z ∧ z ≤ 2*b ∧ z ≤ 2*P ∧ 0 ≤ l ∧ l ≤ b)
    (geom : K ≤ i+3*w-2)
    (cases' : 2*U ≤ s+w-3 ∨
     (2*U ≤ K+z-2*b-l-P ∧
       (2*U ≤ K-P-1+z-2*b ∨ t-2*w ≤ 2*(b+l) ∨
         2*U ≤ K-P-l+2*w-t+2*l ∨
         4*U ≤ 2*(K-P)+2*w-t))) :
    2*U ≤ s+w-3 ∨ 4*U ≤ 3*i+8*w-6 := by
  rcases cases' with big | ⟨raw,rest⟩
  · exact .inl big
  apply Or.inr
  rcases rest with h | h | h | h
  · grind
  · grind
  · have := zero_gain w t l b z P U K (by grind) raw h
      (by grind) (by grind)
    grind
  · have := nonzero_gain w t z P U K (by grind) h (by grind)
    grind

theorem top_only (i l j r t m : R) (rank : t=2-i-2*l) (cost : r ≤ 2*j)
    (proj : 2*m ≤ -2+2*l-6*j+i+r) :
    2*m ≤ -4*j-t := by grind

theorem switchpoint (i w : R) (a : 9*w+8*i=10) (b : 3*i+8*w=6) :
    37*i=26 ∧ 37*w=18 := by grind

theorem map_bounds (i w : R) :
    (51*(w+i)<59 ∨ 9*w+8*i<10 ∨ 3*i+8*w<6) ↔
    (17*i ≤ 7 ∧ 51*(w+i)<59 ∨
     7 ≤ 17*i ∧ 37*i ≤ 26 ∧ 9*w+8*i<10 ∨
     26 ≤ 37*i ∧ 3*i+8*w<6) := by grind

theorem norm_budget (i w l j k o b N S : R) (ho : 0 ≤ o) (hs : j+k=b+o)
    (rank : N=2-i-2*l)
    (bd : 2*S ≤ -4*(j+k)+2*w-N) :
    2*(2*b+S-l) ≤ 2*w-(2-i) := by grind

theorem small_mask (s i w l b j k : R)
    (len : s=i+w ∧ 1 ≤ s ∧ s+w ≤ 2 ∧ 0 ≤ w)
    (small : 2*(b+l) < 2-i-2*w) (mask : j ≤ b ∧ k ≤ b ∧ l ≤ b ∧ 0 ≤ b ∧ 0 ≤ l) :
    i+2*l+2*j < 2 ∧ i+2*l+2*k < 2 ∧ 2*b < 1 ∧ i+2*l < 2 := by grind

theorem raw_drop (K P U l z b t w : R) (hz : 0 ≤ z ∧ z ≤ 2*P ∧ z ≤ 2*b)
    (h : 2*U ≤ K+z-2*b-l-P)
    (stop : t-2*w ≤ 2*(b+l) ∧ 0 ≤ l) :
    4*U ≤ 2*K-(t-2*w) := by grind

theorem threshold : ∃ i w b z P l U K : Rat,
    3*i+8*w=6 ∧ i+2*w<2 ∧ i+3*w>2 ∧
    U=0 ∧ K=i+3*w-2 ∧ z=0 ∧ P=0 ∧ l=0 ∧
    2*U=K+z-2*b-l-P ∧ 4*U=2*(K-P)+2*w-(2-i) := by
  exact ⟨1,3/8,1/16,0,0,0,0,1/8,by decide +kernel⟩

theorem edge_variance {B : Type} [CommRing B] (x y z : B) :
    3*(x^2+y^2+z^2)-(x+y+z)^2=(x-y)^2+(y-z)^2+(z-x)^2 := by grind

theorem parity_four {A : Type} [CommRing A] (x y z v : A)
    (h : x*x=1) (hy : y*y=1) (hz : z*z=1) (hv : v*v=1) :
    (1-x*y*z*v)^2=2*(1-x*y*z*v) := by
  have e : (x*y*z*v)^2=x*x*(y*y)*(z*z)*(v*v) := by grind
  rw [h,hy,hz,hv] at e
  grind

end MixedIncidence
