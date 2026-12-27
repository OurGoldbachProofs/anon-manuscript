import UniformFaltingsCHMAndHigherRankChabauty.UfcOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial

theorem smoothLeft : (cubic 1 0 2 1).Separable := by
  apply bezout (u := 27 - 36*X) (v := 16 - 9*X + 12*X^2) (c := 59) (by decide)
  norm_num [cubic, derivative_mul, derivative_pow,map_ofNat]
  ring

theorem smoothRight : (cubic 1 2 0 1).Separable := by
  apply bezout (u := 59 + 24*X) (v := -6 - 25*X - 8*X^2) (c := 59) (by decide)
  norm_num [cubic, derivative_mul, derivative_pow,map_ofNat]
  ring

theorem splitSmooth : SmoothSix (evenSix 1 0 2 1) :=
  smoothQuotient one_ne_zero one_ne_zero smoothLeft

theorem splitInfinity (y : ℚ) : On (evenSix 1 0 2 1) (none,y) ↔ y = 1 ∨ y = -1 :=
  infinity_pair (by rw [evenTop,one_pow]) y

theorem splitImages :
    On (evenSix 1 0 2 1) (some 1,2) ∧ On (evenSix 1 0 2 1) (some (-1),2) ∧
    first (some 1,2) = some (1,2) ∧ first (some (-1),2) = some (1,2) ∧
    second (some 1,2) = some (1,2) ∧ second (some (-1),2) = some (1,-2) := by
  norm_num [On,evenSix,cubic,first,second,reciprocal]

theorem independentOrbits :
    (Set.range (fun n : ℕ => (tangent 0 2)^[n] (tangent 0 2 (1,2)))).Infinite ∧
    (Set.range (fun n : ℕ => (tangent 2 0)^[n] (tangent 2 0 (1,2)))).Infinite := by
  have h : tangent 0 2 (1,2) = (-7/16,-13/64) := by norm_num [tangent]
  have h' : tangent 2 0 (1,2) = (-15/16,89/64) := by norm_num [tangent]
  rw [h,h']
  exact ⟨orbitInfinite (by norm_num [locus]) ⟨-7,16,by decide,by decide,by decide,by norm_num⟩,
    orbitInfinite (by norm_num [locus]) ⟨-15,16,by decide,by decide,by decide,by norm_num⟩⟩

theorem splitRelations {G E F : Type*} [AddCommGroup G] [AddCommGroup E] [AddCommGroup F]
    (L : G →+ E) (R : G →+ F) (D H : G)
    (hL : L H = L D) (hR : R H = - R D)
    (hi : ∀ m : ℤ, m • L D = 0 → m = 0) (hj : ∀ m : ℤ, m • R D = 0 → m = 0)
    {m n : ℤ} (h : m • D + n • H = 0) : m = 0 ∧ n = 0 := by
  have hl := congrArg L h
  have hr := congrArg R h
  simp only [map_add,map_zsmul,map_zero,hL] at hl
  simp only [map_add,map_zsmul,map_zero,hR,smul_neg] at hr
  have hm := hi (m+n) (by rw [add_smul]; exact hl)
  have hn := hj (m-n) (by rw [sub_smul,sub_eq_add_neg]; exact hr)
  omega

end Ufc
