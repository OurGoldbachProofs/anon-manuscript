import TwistCompatibility.Elliptic.Mixed.SquareLift
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Isogeny

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem nonsquare_translate {u c : ZMod p} (h : ¬ IsSquare u) (hc : c ≠ 0) :
    ∃ z : ZMod p, ¬ IsSquare (c+z^2) := by
  by_contra! h'
  have a (n : ℕ) : IsSquare (c*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp ih
      simpa [mul_add,hz,add_comm] using h' z
  apply h
  have he := a (u/c).val
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ hc] at he
  exact he

theorem double_negative {u v : ZMod p} (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) :
    IsSquare (u*v) := by
  have a : u ≠ 0 := by rintro rfl; simp at hu
  have b : v ≠ 0 := by rintro rfl; simp at hv
  apply (quadraticChar_one_iff_isSquare (mul_ne_zero a b)).mp
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hu,
    quadraticChar_neg_one_iff_not_isSquare.mpr hv,neg_one_mul,neg_neg]

theorem small_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

theorem lift_unit (hp : p ≠ 2) (a : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0)
    (hs : IsSquare (PadicInt.toZMod a)) : IsSquare (a : ℚ_[p]) := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have ht : PadicInt.toZMod (z.val : ℤ_[p]) = z := by
    rw [map_natCast,ZMod.natCast_zmod_val]
  have hn : z ≠ 0 := by rintro rfl; simp_all
  obtain ⟨x,hx⟩ := odd_square hp (a := a) (b := z.val) (by rw [ht]; exact hn) (by rw [ht,hz])
  exact (isSquare_iff_exists_sq _).mpr ⟨x,hx.symm⟩

/-- The zero-slope case uses the simple root of X²-cX+e.
No lifting of a singular square root is needed. -/
theorem lift_root (c e : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0) (he : PadicInt.toZMod e = 0) :
    ∃ x : ℤ_[p], PadicInt.toZMod x = PadicInt.toZMod c ∧ x^2 - c*x + e = 0 := by
  let f : Polynomial ℤ_[p] := X^2 - C c * X + C e
  have hn : ‖c‖ = 1 := le_antisymm (PadicInt.norm_le_one c) (not_lt.mp (mt (small_iff c).mpr hc))
  have hd : aeval c f.derivative = c := by
    simp [f,derivative_pow]
    ring
  have hf : aeval c f = e := by simp [f,sq]
  have h : ‖aeval c f‖ < ‖aeval c f.derivative‖^2 := by
    rw [hf,hd,hn,one_pow]
    exact (small_iff e).mp he
  obtain ⟨x,hx,hu,_⟩ := hensels_lemma h
  rw [hd,hn,← small_iff,map_sub,sub_eq_zero] at hu
  exact ⟨x,hu,by simpa [f] using hx⟩

theorem lift_point (hp : p ≠ 2) (c e : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0)
    (he : PadicInt.toZMod e = 0) (z : ZMod p) (hz : PadicInt.toZMod c + z^2 ≠ 0) :
    ∃ (x : ℤ_[p]) (y : ℚ_[p]), PadicInt.toZMod x = PadicInt.toZMod c + z^2 ∧
      y^2 = (x : ℚ_[p]) * (x^2 - (c : ℚ_[p])*x + (e : ℚ_[p])) := by
  by_cases hs : z = 0
  · obtain ⟨x,hx,hr⟩ := lift_root c e hc he
    refine ⟨x,0,by simp [hs,hx],?_⟩
    rw [← PadicInt.coe_mul,← PadicInt.coe_pow,← PadicInt.coe_sub,← PadicInt.coe_add,hr]
    simp
  let x := c + (z.val : ℤ_[p])^2
  have hm : PadicInt.toZMod x = PadicInt.toZMod c + z^2 := by
    simp [x]
  let t := x * (x^2 - c*x + e)
  have ht : PadicInt.toZMod t = (PadicInt.toZMod x * z)^2 := by
    unfold t
    simp only [map_mul,map_add,map_sub,map_pow,he,hm]
    ring
  have hn : PadicInt.toZMod t ≠ 0 := by
    rw [ht,hm]
    exact pow_ne_zero _ (mul_ne_zero hz hs)
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp
    (lift_unit hp t hn ((isSquare_iff_exists_sq _).mpr ⟨_,ht⟩))
  exact ⟨x,y,hm,by simpa [t] using hy.symm⟩

/-- The x-coordinate descent on the 2-isogenous curve. The trivial class
is supplied by infinity. -/
def inImage {k : Type} [Field k] (c e u : k) : Prop :=
  IsSquare u ∨ ∃ x y : k, x ≠ 0 ∧ y^2 = x * (x^2 - c*x + e) ∧ IsSquare (x*u)

theorem all_units (hp : p ≠ 2) (c e u : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0)
    (he : PadicInt.toZMod e = 0) (hu : PadicInt.toZMod u ≠ 0) :
    inImage (c : ℚ_[p]) e u := by
  by_cases hs : IsSquare (PadicInt.toZMod u)
  · exact Or.inl (lift_unit hp u hu hs)
  obtain ⟨z,hz⟩ := nonsquare_translate hs hc
  have hn : PadicInt.toZMod c + z^2 ≠ 0 := by intro h; rw [h] at hz; simp at hz
  obtain ⟨x,y,hx,hy⟩ := lift_point hp c e hc he z hn
  have hn' : PadicInt.toZMod x ≠ 0 := by rwa [hx]
  have hx' : x ≠ 0 := by rintro rfl; rw [map_zero] at hn'; contradiction
  refine Or.inr ⟨x,y,PadicInt.coe_eq_zero.not.mpr hx',hy,?_⟩
  rw [← PadicInt.coe_mul]
  apply lift_unit hp
  · rw [map_mul]
    exact mul_ne_zero hn' hu
  rw [map_mul,hx]
  exact double_negative hz hs

end TwistCompatibility.Elliptic.Mixed.Isogeny
