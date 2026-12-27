import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Series
open PowerSeries
noncomputable section

variable {R k : Type} [CommRing R] [Field k]

/-- A presentation retaining the lower-coefficient divisibility information.
The error D may be an arbitrary series. -/
def Prepared (p : R) (f : PowerSeries R) (m l : ℕ) :=
  ∃ D u : PowerSeries R, IsUnit u ∧ f = C p ^ m * (X ^ l + C p * D) * u

def Good (π : R →+* k) (f : PowerSeries R) (l : ℕ) :=
  (PowerSeries.map π f).order = l

theorem first (π : R →+* k) (f : PowerSeries R) (l : ℕ) :
    Good π f l ↔ π (coeff l f) ≠ 0 ∧ ∀ i < l, π (coeff i f) = 0 := by
  simp only [Good,order_eq_nat,coeff_map]

theorem product {π : R →+* k} {f g : PowerSeries R} {l n : ℕ}
    (a : Good π f l) (b : Good π g n) : Good π (f*g) (l+n) := by
  unfold Good at *
  rw [map_mul,order_mul,a,b,Nat.cast_add]

theorem unit {π : R →+* k} {f : PowerSeries R} (u : IsUnit f) : Good π f 0 := by
  rw [first]
  exact ⟨by rw [coeff_zero_eq_constantCoeff]; exact ((u.map constantCoeff).map π).ne_zero,
    fun i hi => (Nat.not_lt_zero _ hi).elim⟩

theorem detect {p : R} (π : R →+* k) (hp : π p = 0) {f : PowerSeries R} {m l n : ℕ}
    (w : Prepared p f m l) : Good π f n ↔ m = 0 ∧ l = n := by
  obtain ⟨D,u,hu,rfl⟩ := w
  have v := unit (π := π) hu
  unfold Good at *
  cases m with
  | zero =>
    simp only [map_mul,map_add,map_pow,map_C,hp,map_zero,map_X,pow_zero,one_mul,zero_mul,add_zero,
      order_mul,order_X_pow,v,Nat.cast_zero,Nat.cast_inj,true_and]
  | succ m =>
    simp [map_mul,map_pow,map_C,hp,order_zero]

theorem constant {p : R} (π : R →+* k) (hp : π p = 0) {f : PowerSeries R} {m l : ℕ}
    (w : Prepared p f m l) :
    π (constantCoeff f) ≠ 0 ↔ m = 0 ∧ l = 0 := by
  rw [← detect π hp w,first,coeff_zero_eq_constantCoeff]
  simp

theorem constant_unit {p : R} (π : R →+* k) (hp : π p = 0) {f : PowerSeries R} {m l : ℕ}
    (w : Prepared p f m l) (u : IsUnit (constantCoeff f)) :
    IsUnit f ∧ m = 0 ∧ l = 0 :=
  ⟨isUnit_iff_constantCoeff.mpr u,(constant π hp w).mp (u.map π).ne_zero⟩

theorem finite_layer_unit {S : Type} [CommRing S] (ev : PowerSeries R →+* S)
    (red : S →+* k) {p : R} (hp : red (ev (C p)) = 0) (hx : red (ev X) = 0)
    {f : PowerSeries R} {m l : ℕ} (w : Prepared p f m l) :
    red (ev f) ≠ 0 ↔ m = 0 ∧ l = 0 := by
  obtain ⟨D,u,hu,rfl⟩ := w
  have un := ((hu.map ev).map red).ne_zero
  cases m <;> cases l <;> simp [hp,hx,un]

/-- Normalization by the uniformizer in a ramified layer. -/
theorem layer {S : Type} [CommRing S] (ev : PowerSeries R →+* S)
    (red : S →+* k) {p : R} {e m l : ℕ} {c : S} {f : PowerSeries R}
    (w : Prepared p f m l) (ram : ev (C p) = ev X ^ e * c)
    (hc : red c ≠ 0) (hx : red (ev X) = 0) (small : l < e) :
    ∃ z, red z ≠ 0 ∧ ev f = ev X ^ (e*m+l) * z := by
  obtain ⟨D,u,hu,rfl⟩ := w
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt small
  refine ⟨c^m * (1 + ev X^(r+1)*c*ev D)*ev u,?_,?_⟩
  · simp [hx,hc,((hu.map ev).map red).ne_zero]
  simp only [map_mul,map_add,map_pow,ram,mul_pow,pow_add,pow_mul]
  ring

theorem unique_exponent {S : Type} [CommRing S] [IsDomain S] (red : S →+* k)
    {x a b : S} (nz : x ≠ 0) (hx : red x = 0) (ha : red a ≠ 0) (hb : red b ≠ 0)
    {i j : ℕ} (eq : x^i*a = x^j*b) : i = j := by
  have no (u v : S) (h : red u ≠ 0) (r s : ℕ) (lt : r < s)
      (e : x^r*u = x^s*v) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [Nat.add_assoc,pow_add, mul_assoc] at e
    have a' := mul_left_cancel₀ (pow_ne_zero _ nz) e
    apply h
    rw [a']
    simp [hx]
  exact le_antisymm (le_of_not_gt (fun h => no b a hb _ _ h eq.symm))
    (le_of_not_gt (fun h => no a b ha _ _ h eq))

theorem small_reading (e m l n : ℕ) (lt : n < e) (eq : e*m+l = n) :
    m = 0 ∧ l = n := by
  cases m with
  | zero => simp_all
  | succ m => rw [Nat.mul_succ] at eq; omega

/-- Same constant, opposite conclusions even at arbitrarily large even length. -/
theorem ambiguity (p : R) (π : R →+* k) (hp : π p = 0) (t : ℕ) (pos : 0 < t) :
    ∃ f g : PowerSeries R, Prepared p f 0 (2*t) ∧ Prepared p g (2*t) 0 ∧
      constantCoeff f = p^(2*t) ∧ constantCoeff g = p^(2*t) ∧
      Good π f (2*t) ∧ ¬ ∃ n, Good π g n := by
  let f : PowerSeries R := (X+C p)^(2*t)
  let g : PowerSeries R := C p^(2*t)
  have h : Prepared p f 0 (2*t) := by
    have d : C p ∣ f-X^(2*t) := by
      have q := sub_dvd_pow_sub_pow (X+C p) X (2*t)
      rw [show X+C p-X = C p by ring] at q
      exact q
    obtain ⟨D,hD⟩ := d
    exact ⟨D,1,isUnit_one,by simp only [pow_zero,one_mul,mul_one,← hD]; ring⟩
  have i : Prepared p g (2*t) 0 := ⟨0,1,isUnit_one,by simp [g]⟩
  refine ⟨f,g,h,i,by simp [f],by simp [g],(detect π hp h).mpr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨n,c⟩
  have := ((detect π hp i).mp c).1
  omega

end
end Series
end EquivariantIwasawaTwists
