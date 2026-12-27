import CentralSimpleAlgebrasAndCubics.EisenWildKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

/-! Every unit modulo nine is a rational unit times a power of each of
`w` and `2-w`. The first exponent is precisely the cubic norm character. -/

namespace Wild

lemma S_int (a : ℤ) : S (a : E) = (a : ZMod 9) := by simp [S]

lemma B_int (a : ℤ) : B (a : E) = 0 := by simp [B]

lemma kernelShape (x : E) (hx : ramified x ≠ 0) (hc : character x = 0) :
    ∃ (j : ℕ) (a : ℤ), j < 3 ∧ ninth x = ninth (a : E) * ninth (2-w)^j := by
  have aux : ∀ t : ZMod 9, digit t = 0 → t = 0 ∨ t = 8 ∨ t = 7 := by decide
  have hs := clearSlope hx
  let s : ℤ := x.re + x.im
  have hcast : (s : ZMod 9) = S x := by simp [s,S]
  rcases aux (slope x) hc with h|h|h
  · refine ⟨0,s,by decide,?_⟩
    rw [pow_zero,mul_one,ninth_coords,S_int,B_int,hcast,← hs,h,mul_zero]
    exact ⟨rfl,rfl⟩
  · refine ⟨1,s,by decide,?_⟩
    rw [pow_one,← map_mul,ninth_coords,S_mul,B_mul,S_int,B_int,hcast,
      show S (2-w) = 1 from rfl,show B (2-w) = 8 from rfl,← hs,h]
    simp
  · refine ⟨2,4*s,by decide,?_⟩
    have four : ∀ a : ZMod 9, 4*a*7 = a ∧ 4*a*4 = a*7 := by decide
    rw [← map_pow,← map_mul,ninth_coords,S_mul,B_mul,S_int,B_int,Int.cast_mul,Int.cast_ofNat,
      hcast,show S ((2-w)^2) = 7 from rfl,show B ((2-w)^2) = 4 from rfl,← hs,h]
    simp only [mul_zero,zero_mul,sub_zero,add_zero,(four (S x)).1,(four (S x)).2,and_self]

lemma cancelTwice (i : ℕ) : w^(2*i) * w^i = 1 := by
  rw [← pow_add,show 2*i+i=3*i by omega,pow_mul,w_cube,one_pow]

theorem rayShape (x : E) (hx : ramified x ≠ 0) :
    ∃ (j : ℕ) (a : ℤ), j < 3 ∧
      ninth x = ninth (a : E) * ninth w ^ (character x).val * ninth (2-w)^j := by
  let i := (character x).val
  let y := x*w^(2*i)
  have hw : ramified (w^(2*i)) = 1 := by rw [map_pow,ramified_w,one_pow]
  have hy : ramified y ≠ 0 := by rw [show y=x*w^(2*i) from rfl,map_mul,hw,mul_one]; exact hx
  have hn : character y = 0 := by
    have tri : ∀ t : ZMod 3, t + 2*t = 0 := by decide
    rw [show y=x*w^(2*i) from rfl,character_mul hx (by rw [hw]; exact one_ne_zero),
      character_w_pow,Nat.cast_mul,Nat.cast_ofNat,show (i : ZMod 3) = character x from
        ZMod.natCast_zmod_val _,tri]
  obtain ⟨j,a,hj,he⟩ := kernelShape y hy hn
  refine ⟨j,a,hj,?_⟩
  calc
    ninth x = ninth y * ninth w ^ i := by
      rw [← map_pow,← map_mul,show y=x*w^(2*i) from rfl,mul_assoc,cancelTwice,mul_one]
    _ = _ := by rw [he,mul_right_comm]

lemma character_other (j : ℕ) : character ((2-w)^j) = 0 := by
  have he : ramified (2-w) = 1 := by rw [ramified_apply]; decide
  induction j with
  | zero => rw [pow_zero]; decide
  | succ j ih =>
    rw [pow_succ,character_mul (by rw [map_pow,he,one_pow]; exact one_ne_zero)
      (by rw [he]; exact one_ne_zero),ih,zero_add]
    decide

lemma ramified_congr {x y : E} (h : ninth x = ninth y) : ramified x = ramified y := by
  rw [← down_S,← down_S,(ninth_coords _ _).mp h |>.1]

theorem rayValue (x : E) (hx : ramified x ≠ 0) (a : ℤ) (i j : ℕ)
    (h : ninth x = ninth (a : E) * ninth w ^ i * ninth (2-w)^j) :
    character x = i := by
  rw [← map_pow,← map_pow,← map_mul,← map_mul] at h
  rw [ramified_congr h,map_mul] at hx
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hx
  have ha' := ha
  rw [map_mul] at ha'
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp ha'
  have he : character (a : E) = 0 := by rw [character,slope,B_int,zero_mul]; decide
  rw [character_congr h,character_mul ha hb,character_mul hc hd,he,character_w_pow,
    character_other,zero_add,add_zero]

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
