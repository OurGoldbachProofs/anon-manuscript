import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbPrimitive
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbHilbertFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Hilbert
open Descent
variable {p : ℕ} [Fact p.Prime] {A B x y z : ℤ}

theorem pairSquare {a b u v : ZMod p} (ha : a ≠ 0) (_hb : b ≠ 0)
    (nz : ¬ (u=0 ∧ v=0)) (e : a*u^2+b*v^2=0) : IsSquare (-a*b) := by
  have hv : v ≠ 0 := by
    intro t
    exact nz ⟨by simpa [ha,t] using e,t⟩
  refine ⟨a*u/v,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hv)]
  linear_combination -a*e

theorem cancelPrime (eq : x^2=p*y) : (p:ℤ) ∣ x ∧ x^2=(p:ℤ)*y ∧ (p:ℤ) ∣ y := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨u,e⟩ := pr.dvd_of_dvd_pow (show (p:ℤ) ∣ x^2 from ⟨y,eq⟩)
  refine ⟨⟨u,e⟩,eq,⟨u^2,?_⟩⟩
  apply mul_left_cancel₀ pr.ne_zero
  rw [← eq,e,mul_pow]; ring

theorem oneOdd (na : (A:ZMod p) ≠ 0) (nb : (B:ZMod p) ≠ 0)
    (nz : Primitive x y z) (eq : x^2=A*y^2+p*B*z^2) : legendreSym p A = 1 := by
  have er : (x:ZMod p)^2=(A:ZMod p)*y^2 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) eq
  have ny : (y:ZMod p) ≠ 0 := by
    intro h
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    rw [hb] at eq
    have E : x^2=(p:ℤ)*(p*A*b^2+B*z^2) := by linear_combination eq
    obtain ⟨dx,_,dt⟩ := cancelPrime E
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dt
    have vz : (z:ZMod p)=0 := by simpa [nb] using v
    exact nz p Fact.out ⟨dx,⟨_,hb⟩,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp vz⟩
  apply (legendreSym.eq_one_iff p na).mpr
  exact ⟨(x:ZMod p)/y,by rw [← sq,div_pow,er,mul_div_cancel_right₀ _ (pow_ne_zero 2 ny)]⟩

theorem bothOdd (na : (A:ZMod p) ≠ 0) (nb : (B:ZMod p) ≠ 0)
    (nz : Primitive x y z) (eq : x^2=p*A*y^2+p*B*z^2) : legendreSym p (-1)*legendreSym p A*legendreSym p B=1 := by
  obtain ⟨dx,_,dt⟩ := cancelPrime (show x^2=(p:ℤ)*(A*y^2+B*z^2) by linear_combination eq)
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dt
  have e : (A:ZMod p)*y^2+(B:ZMod p)*z^2=0 := by simpa using v
  have sqr := pairSquare na nb (u := y) (v := z) (by
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using
      (show ¬ ((p:ℤ) ∣ y ∧ (p:ℤ) ∣ z) from fun h => nz p Fact.out ⟨dx,h⟩)) e
  rw [← legendreSym.mul,← legendreSym.mul,legendreSym.eq_one_iff p (by simp [na,nb])]
  simpa using sqr

theorem parities (na : (A:ZMod p) ≠ 0) (nb : (B:ZMod p) ≠ 0) (i j : ℕ)
    (nz : Primitive x y z) (eq : x^2=p^(i%2)*A*y^2+p^(j%2)*B*z^2) :
    legendreSym p (-1)^(i*j) * legendreSym p A^j * legendreSym p B^i = 1 := by
  have reduce (t : ℤ) (h : (t:ZMod p) ≠ 0) (k : ℕ) :
      legendreSym p t^k=legendreSym p t^(k%2) := by
    calc
      _ = legendreSym p t^(k%2+2*(k/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,legendreSym.sq_one p h,one_pow,mul_one]
  rw [reduce _ (by simp),reduce A na,reduce B nb,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;>
    simp [hi,hj] at eq ⊢
  · exact oneOdd na nb nz eq
  · exact oneOdd nb na (x := x) (y := z) (z := y) (fun q h ⟨a,b,c⟩ => nz q h ⟨a,c,b⟩)
      (eq.trans (add_comm ..))
  · exact bothOdd na nb nz eq

def ofZ (a : ℤ) (ha : a ≠ 0) := Units.mk0 (a:ℚ) (by exact_mod_cast ha)

omit [Fact p.Prime] in
theorem decomposition (hp : p ≠ 0) (ha : A ≠ 0) :
    (p:ℤ)^order p (ofZ A ha) * unitPart p (ofZ A ha) = A := by
  have h := order_unit p hp (ofZ A ha)
  change (p:ℚ)^order p (ofZ A ha) * unitPart p (ofZ A ha) = (A:ℚ)*((A:ℚ).den:ℚ)^2 at h
  simp only [Rat.den_intCast,Nat.cast_one,one_pow,mul_one] at h
  exact_mod_cast h

theorem unitOrder (h : (A:ZMod p) ≠ 0) (ha : A ≠ 0) :
    order p (ofZ A ha) = 0 ∧ unitPart p (ofZ A ha) = A := by
  have eq := decomposition (Fact.out : p.Prime).ne_zero ha
  have k : order p (ofZ A ha)=0 := by
    by_contra ne
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (eq ▸ dvd_mul_of_dvd_left (dvd_pow (dvd_refl (p:ℤ)) ne) _))
  exact ⟨k,by simpa [k] using eq⟩

theorem normSymbol (hp : p ≠ 2) (ha : A ≠ 0) (hb : B ≠ 0)
    (e : B = x^2-A*y^2) : symbol p (ofZ A ha) (ofZ B hb) = 1 := by
  let i := order p (ofZ A ha)
  let j := order p (ofZ B hb)
  let a := unitPart p (ofZ A ha)
  let b := unitPart p (ofZ B hb)
  have f : (p:ℤ)^(i%2)*a*(p^(i/2)*y)^2=A*y^2 := by
    rw [mul_pow,← pow_mul,show (i/2)*2=2*(i/2) by omega]
    calc
      _ = (p:ℤ)^(i%2+2*(i/2))*a*y^2 := by rw [pow_add]; ring
      _ = _ := by rw [Nat.mod_add_div,decomposition (Fact.out : p.Prime).ne_zero ha]
  have g : (p:ℤ)^(j%2)*b*(p^(j/2):ℤ)^2=B := by
    rw [← pow_mul,show (j/2)*2=2*(j/2) by omega]
    calc
      _ = (p:ℤ)^(j%2+2*(j/2))*b := by rw [pow_add]; ring
      _ = _ := by rw [Nat.mod_add_div,decomposition (Fact.out : p.Prime).ne_zero hb]
  let P (s t u : ℤ) := s^2=(p:ℤ)^(i%2)*a*t^2+(p:ℤ)^(j%2)*b*u^2
  have down (d : ℤ) (hd : d ≠ 0) (s t u : ℤ) (h : P (d*s) (d*t) (d*u)) : P s t u := by
    unfold P at h ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  obtain ⟨s,t,u,he,n⟩ := normalize P down ⟨x,p^(i/2)*y,(p:ℤ)^(j/2),
    by unfold P; rw [f,g,e]; ring,fun v => pow_ne_zero _ (by exact_mod_cast
      (Fact.out : p.Prime).ne_zero : (p:ℤ) ≠ 0) v.2.2⟩
  rw [odd_formula hp,pow_mul,← ZMod.χ₄_eq_neg_one_pow
    ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp),← legendreSym.at_neg_one hp]
  exact parities (unitPart_ne_zero p _) (unitPart_ne_zero p _) i j n he
end Hilbert

end OddOrderTranscendentalBrauerAndEnriquesTowers
