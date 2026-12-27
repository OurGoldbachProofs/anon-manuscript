import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTwistTables
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbHilbertNorm
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEnriquesLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
open Hilbert
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
def fiveUnit : ℚˣ := ofZ 5 (by decide)
variable {x y z : ℤ}

theorem atRamified (m : Model 1 x y z) : (y:ZMod 5)=(x:ZMod 5) ∧ (x:ZMod 5) ≠ 0 := by
  obtain ⟨s,t,u,a,b,_⟩ := ordinary m
  have T : ∀ i j r q k : ZMod 5, r^2=i*j+5*k^2 →
      5*q^2=5*k^2-i^2-2*i*j-2*j^2 → j=i := by decide +kernel
  have h := T x y s t z (by simpa using congrArg (Int.castRingHom (ZMod 5)) a)
    (by simpa using congrArg (Int.castRingHom (ZMod 5)) b)
  refine ⟨h,fun n => ?_⟩
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp n
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (h.trans n)
  norm_num at hl hk
  rw [hl,hk] at a
  obtain ⟨_,_,v⟩ := cancelPrime (p:=5) (show s^2=(5:ℕ)*(5*l*k+z^2) by push_cast; linarith)
  have v' : (5:ℤ) ∣ z^2 := (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right (5:ℤ) l) k)).mp v
  exact m.prim 5 (by decide) ⟨⟨l,hl⟩,⟨k,hk⟩,(Nat.prime_iff_prime_int.mp fivePrime.out).dvd_of_dvd_pow v'⟩

theorem fiveSign (m : Model 1 x y z) (n : x*(x+2*y) ≠ 0) :
    symbol 5 fiveUnit (ofZ _ n) = -1 := by
  obtain ⟨e,h⟩ := atRamified m
  have b : ((x*(x+2*y):ℤ):ZMod 5) ≠ 0 := by
    push_cast; rw [e]; exact (by decide +kernel : ∀ i : ZMod 5, i ≠ 0 → i*(i+2*i) ≠ 0) _ h
  obtain ⟨r,u⟩ := unitOrder b n
  have f : order 5 fiveUnit=1 := by decide +kernel
  rw [odd_formula (by decide),r,u,f]
  simp only [mul_zero,pow_zero,one_mul,pow_one]
  apply (legendreSym.eq_neg_one_iff 5).mpr
  push_cast; rw [e]
  rintro ⟨v,hv⟩
  exact (by decide +kernel : ∀ i v : ZMod 5, i ≠ 0 → i*(i+2*i) ≠ v*v) _ _ h hv

theorem twoSign (m : Model 1 x y z) (n : x*(x+2*y) ≠ 0) :
    symbol 2 fiveUnit (ofZ _ n) = 1 := by
  have a : ((x*(x+2*y):ℤ):ZMod 2) ≠ 0 := by push_cast; simp [oddFirst m,show (2:ZMod 2)=0 by decide]
  have b : ((5:ℤ):ZMod 2) ≠ 0 := by decide
  obtain ⟨i,j⟩ := unitOrder b (by decide)
  rw [fiveUnit,dyadic_formula,i,(unitOrder a n).1,pow_zero,pow_zero,mul_one,mul_one,pow_mul,
    epsilon_unit,j,show ZMod.χ₄ ((5:ℤ):ZMod 4)=1 by decide,one_pow]

variable {p : ℕ} [Fact p.Prime]

theorem pairSign (hp : p ≠ 2) (neq : p ≠ 5) {a b s t : ℤ}
    (na : a ≠ 0) (nb : b ≠ 0) (e : a*b=s^2-5*t^2)
    (h : (a:ZMod p) ≠ 0 ∨ (b:ZMod p) ≠ 0 ∨ IsSquare (5:ZMod p)) :
    symbol p fiveUnit (ofZ a na)=1 := by
  have u : ((5:ℤ):ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 5 neq
  obtain ⟨i,j⟩ := unitOrder u (by decide)
  have formula (c : ℤ) (nc : c ≠ 0) : symbol p fiveUnit (ofZ c nc) =
      legendreSym p 5 ^ order p (ofZ c nc) := by
    simp [fiveUnit,odd_formula hp,i,j]
  rcases h with a'|b'|v
  · rw [formula,(unitOrder a' na).1,pow_zero]
  · have E := normSymbol hp (by decide : (5:ℤ) ≠ 0) (mul_ne_zero na nb) e
    have eq : ofZ _ (mul_ne_zero na nb)=ofZ a na * ofZ b nb := by
      apply Units.ext; simp [ofZ]
    rw [eq,symbol_mul_right] at E
    change symbol p fiveUnit _ * symbol p fiveUnit _=1 at E
    rwa [formula b,(unitOrder b' nb).1,pow_zero,mul_one] at E
  · rw [formula,(legendreSym.eq_one_iff p u).mpr (by simpa using v),one_pow]

theorem goodSign (m : Model 1 x y z) (n : x*(x+2*y) ≠ 0) (hp : p ≠ 2) (neq : p ≠ 5) :
    symbol p fiveUnit (ofZ _ n)=1 := by
  obtain ⟨s,t,u,a,b,_⟩ := ordinary m
  obtain ⟨e,h⟩ := atRamified m
  have ny : y ≠ 0 := by rintro rfl; simp at e; exact h e.symm
  have nw : x+y ≠ 0 := by
    intro w
    have v : (x:ZMod 5)+y=0 := by simpa using congrArg (Int.castRingHom (ZMod 5)) w
    rw [e] at v
    exact (by decide +kernel : ∀ r : ZMod 5, r ≠ 0 → r+r ≠ 0) _ h v
  have split (l : (x:ZMod p)=0) (k : (y:ZMod p)=0) : IsSquare (5:ZMod p) := by
    have Z : (z:ZMod p) ≠ 0 := fun hz => modPrimitive m p Fact.out ⟨l,k,hz⟩
    have g : (s:ZMod p)^2=5*z^2 := by
      simpa [l] using congrArg (Int.castRingHom (ZMod p)) a
    exact ⟨(s:ZMod p)/z,by rw [← sq,div_pow,g,mul_div_cancel_right₀ _ (pow_ne_zero 2 Z)]⟩
  have nx := left_ne_zero_of_mul n
  have nr := right_ne_zero_of_mul n
  have eq : ofZ _ n=ofZ x nx * ofZ (x+2*y) nr := by apply Units.ext; simp [ofZ]
  have v : (x:ZMod p) ≠ 0 ∨ (y:ZMod p) ≠ 0 ∨ IsSquare (5:ZMod p) := by
    by_cases l : (x:ZMod p)=0
    · by_cases k : (y:ZMod p)=0
      · exact .inr (.inr (split l k))
      exact .inr (.inl k)
    exact .inl l
  rw [eq,symbol_mul_right,pairSign hp neq nx ny (s:=s) (t:=z) (by linarith) v,one_mul]
  apply pairSign hp neq nr nw (s:=s) (t:=t) (by linear_combination b-a)
  push_cast
  by_cases l : (x:ZMod p)+2*y=0
  · by_cases k : (x:ZMod p)+y=0
    · exact .inr (.inr (split (by linear_combination 2*k-l) (by linear_combination l-k)))
    exact .inr (.inl k)
  exact .inl l

theorem empty : ¬Point ℚ := by
  intro h
  obtain ⟨d,x,y,z,m⟩ := integral h
  obtain rfl := untwist m
  have n : x*(x+2*y) ≠ 0 := by
    intro k
    have e := congrArg (Int.castRingHom (ZMod 2)) k
    simp [oddFirst m,show (2:ZMod 2)=0 by decide] at e
  let b := ofZ _ n
  have H := reciprocity fiveUnit b (insert 5 (places fiveUnit ∪ places b))
    (by grind) (by grind)
  rw [Finset.prod_eq_single 5] at H
  · have j := fiveSign m n
    exact (by decide : (-1:ℤ) ≠ 1) (j.symm.trans H)
  · intro p hp v
    have place := (Finset.mem_union.mp ((Finset.mem_insert.mp hp).resolve_left v)).elim
      (place_valid _ fiveUnit) (place_valid _ b)
    rcases place with rfl|pr
    · rw [real_formula,ite_eq_right (fun e => (by decide : ¬(fiveUnit:ℚ)<0) e.1)]
    by_cases t : p=2
    · subst p; exact twoSign m n
    have : Fact p.Prime := ⟨pr⟩
    exact goodSign m n t v
  · simp

theorem hasse : Point ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Point ℚ_[p]) ∧ ¬Point ℚ :=
  ⟨atInfinity,finite,empty⟩
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
