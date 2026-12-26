import TwistCompatibility.Elliptic.GlobalPlaces.Depths

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Normalized (Kind charUnit)
open TwistCompatibility.Elliptic.Odd (cl columns closeColumns)

variable {p : ℕ} [Fact p.Prime] {a b d : ℤ} {n : ℕ} {x y : Odd.Class}

def fits (e : F) (c : Kind) (z : F) (w : Restoration.Local) :=
  (Kind.rule e c (z+c.flip e)).test w = 0

def star (p n : ℕ) (a b : ℤ) :=
  if n%2 = 1 then Kind.oddStar (charUnit p a) (charUnit p b)
  else Kind.evenStar (charUnit p a) (charUnit p b) (charUnit p (a-b))

theorem minus_eq (hp : p ≠ 2) : Odd.bit (-1 : ZMod p) = Redei.minus p := by
  have h := cl_unit_int (p := p) (a := -1) (by simp)
  rw [Int.cast_neg,Int.cast_one,Odd.mn,Redei.symbol_minus
    ((Fact.out : p.Prime).odd_of_ne_two hp)] at h
  exact (Prod.mk.inj h).2

theorem class_twist (ha : a ≠ 0) (hd : (d : ZMod p) ≠ 0) :
    cl ((d : ℚ_[p])*(a : ℚ_[p])) = ((depth p a : F), charUnit p a + Redei.symbol d p) := by
  rw [Odd.cl_mul (Odd.nonzero_norm (norm_unit hd)) (Int.cast_ne_zero.mpr ha),
    cl_unit_int hd,integral_class p ha,Prod.mk_add_mk,zero_add,add_comm]

theorem cluster (h : Depths p n 1 a b) : Odd.Cluster (a : ℚ_[p]) b := by
  refine ⟨h.toDistinct.cast p,?_,?_⟩
  · exact not_lt.mp (fun e => by
      have := (less h.right h.left).mp e
      have := h.first
      have := h.second
      omega)
  rw [← Int.cast_sub,norm_formula p (sub_ne_zero.mpr h.apart),
    norm_formula p h.right,h.diff,h.second]

theorem star_iff (hp : p ≠ 2) (h : Depths p n 1 a b) (hd : (d : ZMod p) ≠ 0)
    : Odd.Hit ((d : ℚ_[p])*(a : ℚ_[p])) ((d : ℚ_[p])*(b : ℚ_[p])) x y (x+y) ↔
    fits (Redei.minus p) (star p n a b) (Redei.symbol d p) (columns x y) := by
  have hs := Odd.twist_cluster (cluster h) (Odd.nonzero_norm (norm_unit hd))
  have hb := class_twist h.right hd
  rw [h.second,Nat.cast_one] at hb
  rw [Odd.torsion_image hp hs (by rw [hb]),Odd.twice,and_iff_right rfl,
    Odd.torsion_pattern hs.toDistinct,Odd.mn,minus_eq hp,← mul_sub,← Int.cast_sub,hb,
    class_twist h.left hd,class_twist (sub_ne_zero.mpr h.apart) hd,h.first,h.diff,
    Nat.cast_add,Nat.cast_one]
  by_cases ho : n%2 = 1
  · have hn : (n:F) = 1 := by rw [← ZMod.natCast_mod,ho,Nat.cast_one]
    rw [hn,CharTwo.add_self_eq_zero]
    have hlt := (less h.left h.right).mpr (by rw [h.first,h.second]; omega)
    have he := Odd.small_left hp hlt
    rw [← Int.cast_sub,Odd.cl_neg (Int.cast_ne_zero.mpr h.right),Odd.mn,minus_eq hp,
      integral_class p (sub_ne_zero.mpr h.apart),integral_class p h.right] at he
    rw [star,ite_eq_left ho]
    exact (Odd.odd_chart _ _ _ _ _ _ _ (Prod.mk.inj he).2)
  have hn : (n:F) = 0 := by rw [← ZMod.natCast_mod,show n%2 = 0 by omega,Nat.cast_zero]
  rw [hn,zero_add]
  rw [star,ite_eq_right ho,fits,Kind.flip,add_zero]
  exact (Odd.even_chart _ _ _ _ _ _ _)
  all_goals simp

theorem node_iff (hp : p ≠ 2) (h : Depths p n 0 a b) (hn : 0 < n)
    (hd : (d : ZMod p) ≠ 0) :
    Odd.Hit ((d : ℚ_[p])*(a : ℚ_[p])) ((d : ℚ_[p])*(b : ℚ_[p])) x y (x+y) ↔
    fits (Redei.minus p) (.node (charUnit p b) (n%2 == 0)) (Redei.symbol d p)
      (closeColumns x y) := by
  have hs : Odd.Node (a : ℚ_[p]) b := by
    refine ⟨Int.cast_ne_zero.mpr h.left,?_,?_⟩
    · have he := (less h.left (one_ne_zero : (1:ℤ) ≠ 0) (p := p)).mpr
        (by rw [h.first]; simpa [depth] using hn)
      simpa using he
    rw [norm_formula p h.right,h.second]
    simp
  have hn' : Odd.Node ((d : ℚ_[p])*(a : ℚ_[p])) ((d : ℚ_[p])*(b : ℚ_[p])) :=
    ⟨mul_ne_zero (Odd.nonzero_norm (norm_unit hd)) hs.left,
      by rw [norm_mul,norm_unit hd,one_mul]; exact hs.small,
      by rw [norm_mul,norm_unit hd,one_mul,hs.right]⟩
  rw [← Odd.range_iff hp hn'.distinct,Odd.multiplicative_mask hp hs (norm_unit hd),
    Odd.twice,and_iff_right rfl]
  have hpar : decide ((n:F) = 0) = (n%2 == 0) := by
    rw [← ZMod.natCast_mod]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with he|he <;> rw [he] <;> decide
  simp only [integral_class p h.right,integral_class p h.left,cl_unit_int hd,
    h.first,add_zero,hpar]
  rw [← minus_eq hp]
  rfl

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
