import CentralSimpleAlgebrasAndCubics.EisenCassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

/-!
A cubic character of the units modulo nine. Write an Eisenstein integer as
`S + B * (w - 1)`. The slope `B/S` takes nine values, so the addition rule
for the character reduces to a table on nine slopes instead of all unit pairs.
-/

namespace Wild

def S (x : E) : ZMod 9 := (x.re : ZMod 9) + x.im
def B (x : E) : ZMod 9 := x.im

def down : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

lemma down_S (x : E) : down (S x) = ramified x := by
  rw [S, map_add, map_intCast, map_intCast, ramified_apply]

lemma invert {a : ZMod 9} (h : down a ≠ 0) : a * a ^ 5 = 1 := by
  have aux : ∀ t : ZMod 9, down t ≠ 0 → t * t ^ 5 = 1 := by decide
  exact aux a h

lemma ninth_coords (x y : E) : ninth x = ninth y ↔ S x = S y ∧ B x = B y := by
  rw [ninth_eq]
  have e (t : ℤ) : (9 : ℤ) ∣ t ↔ (t : ZMod 9) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t 9).symm
  rw [e,e,Int.cast_sub,Int.cast_sub,sub_eq_zero,sub_eq_zero]
  simp only [S,B]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by rw [h,k],k⟩
  · rintro ⟨h,k⟩
    rw [k] at h
    exact ⟨add_right_cancel h,k⟩

lemma S_mul (x y : E) : S (x*y) = S x*S y - 3*B x*B y := by
  simp [S,B]
  ring

lemma B_mul (x y : E) : B (x*y) = S x*B y + B x*S y - 3*B x*B y := by
  simp [S,B]
  ring

def slope (x : E) : ZMod 9 := B x * (S x) ^ 5

def compose (t u : ZMod 9) : ZMod 9 :=
  (t + u - 3*t*u) * (1 - 3*t*u) ^ 5

def digit (t : ZMod 9) : ZMod 3 := ↑((t.val + 2) / 3)

/-- Invariant in thirds, normalized to send `w` to one. -/
def character (x : E) : ZMod 3 := digit (slope x)

lemma clearSlope {x : E} (hx : ramified x ≠ 0) : S x * slope x = B x := by
  rw [slope, mul_left_comm, invert (by rwa [down_S]), mul_one]

lemma slope_mul {x y : E} (hx : ramified x ≠ 0) (hy : ramified y ≠ 0) :
    slope (x*y) = compose (slope x) (slope y) := by
  have hd : ∀ a : ZMod 9, (1-3*a) * (1-3*a) ^ 5 = 1 := by decide
  have e₁ : S (x*y) = S x*S y*(1-3*(slope x*slope y)) := by
    rw [S_mul, ← clearSlope hx, ← clearSlope hy]
    ring
  have e₂ : B (x*y) = S x*S y*(slope x+slope y-3*slope x*slope y) := by
    rw [B_mul, ← clearSlope hx, ← clearSlope hy]
    ring
  have hxy : ramified (x*y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx hy
  have hi : S (x*y) * (S (x*y)) ^ 5 = 1 := invert (by rwa [down_S])
  have h : S (x*y) * compose (slope x) (slope y) = B (x*y) := by
    rw [e₁,e₂,compose, mul_assoc 3 (slope x),mul_mul_mul_comm,hd,mul_one]
  rw [slope, ← h, mul_right_comm, hi, one_mul]

lemma character_mul {x y : E} (hx : ramified x ≠ 0) (hy : ramified y ≠ 0) :
    character (x*y) = character x + character y := by
  have aux : ∀ t u : ZMod 9, digit (compose t u) = digit t + digit u := by decide
  exact (congrArg digit (slope_mul hx hy)).trans (aux _ _)

lemma character_congr {x y : E} (h : ninth x = ninth y) : character x = character y := by
  obtain ⟨hs,hb⟩ := (ninth_coords _ _).mp h
  rw [character,character,slope,slope,hs,hb]

lemma character_w : character w = 1 := by decide

lemma ramified_w : ramified w = 1 := by rw [ramified,eval_root]

lemma character_w_pow (n : ℕ) : character (w^n) = n := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero]; decide
  | succ n ih =>
    rw [pow_succ,character_mul (by rw [map_pow,ramified_w,one_pow]; exact one_ne_zero)
      (by rw [ramified_w]; exact one_ne_zero),ih,character_w,Nat.cast_succ]

theorem onto (i : ZMod 3) : ∃ x : E, ramified x ≠ 0 ∧ character x = i :=
  ⟨w ^ i.val, by rw [map_pow,ramified_w,one_pow]; exact one_ne_zero,
    by rw [character_w_pow,ZMod.natCast_zmod_val]⟩

theorem chart_one (z : E) (hr : (9 : ℤ) ∣ z.re) (hi : ¬ (3 : ℤ) ∣ z.im) :
    ramified z ≠ 0 ∧ character z = 1 := by
  have he : (z.re : ZMod 9) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  have hs : S z = B z := by rw [S,he,zero_add,B]
  have hu : ramified z ≠ 0 := by
    rw [← down_S,hs,B,map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hi
  refine ⟨hu, ?_⟩
  rw [character,slope,← hs,invert (by rwa [down_S])]
  decide

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
