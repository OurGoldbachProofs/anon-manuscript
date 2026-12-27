import K3HassePrincipleAndAllOrderFibrations.KhfPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Lind
open Descent
variable {p : ℕ} [Fact p.Prime]

def Quartic (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ z ≠ 0) ∧ 2*y^2=x^4-p*z^4

def Exceptional (p : ℕ) : Prop :=
  p%8 = 1 ∧ (2:ZMod p)^((p-1)/4) = -1

theorem primitive {p : ℕ} (h : Quartic p ℚ) :
    ∃ x z y : ℤ, Primitive x z 0 ∧ y^2=2*(x^4-p*z^4) := by
  let P (x z t : ℤ) := t=0 ∧ IsSquare (2*(x^4-p*z^4))
  have down (d : ℤ) (hd : d ≠ 0) (x z t : ℤ) (e : P (d*x) (d*z) (d*t)) : P x z t := by
    refine ⟨(mul_eq_zero.mp e.1).resolve_left hd, square_scale (pow_ne_zero 2 hd) ?_⟩
    rw [show (d^2)^2*(2*(x^4-p*z^4))=2*((d*x)^4-p*(d*z)^4) by ring]
    exact e.2
  obtain ⟨x,y,z,n,e⟩ := h
  obtain ⟨d,a,b,_,hd,hx,hz,_⟩ := clearThree x z 0
  have q : P a b 0 := by
    refine ⟨rfl,Rat.isSquare_intCast_iff.mp ⟨2*d^2*y,?_⟩⟩
    push_cast
    rw [← hx,← hz]
    linear_combination -2*d^4*e
  obtain ⟨u,v,t,⟨rfl,w,hw⟩,np⟩ := normalize P down ⟨a,b,0,q,by
    rintro ⟨rfl,rfl,_⟩
    simp [hd] at hx hz
    simp [hx,hz] at n⟩
  exact ⟨u,v,w,np,by rw [sq,hw]⟩

theorem notAtPrime {x z y : ℤ} (np : Primitive x z 0)
    (e : y^2=2*(x^4-p*z^4)) (hp : p ≠ 2) : (x:ZMod p) ≠ 0 := by
  intro h
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have xp := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  have yp : (p:ℤ) ∣ y := pr.dvd_of_dvd_pow (n := 2) (e.symm ▸
    dvd_mul_of_dvd_right (dvd_sub (dvd_pow xp (by decide : 4 ≠ 0)) (dvd_mul_right _ _)) _)
  obtain ⟨u,hu⟩ := xp
  obtain ⟨v,hv⟩ := yp
  rw [hu,hv] at e
  have e' : 2*z^4 = (p:ℤ)*(2*p^2*u^4-v^2) := by
    apply mul_left_cancel₀ pr.ne_zero
    linear_combination e
  have n2 : ¬(p:ℤ) ∣ 2 := fun d => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    (by exact_mod_cast d))
  exact np p Fact.out ⟨⟨u,hu⟩,pr.dvd_of_dvd_pow ((pr.dvd_or_dvd (show (p:ℤ) ∣ 2*z^4 from
    ⟨_,e'⟩)).resolve_left n2),dvd_zero _⟩

theorem splitFactors {x z y : ℤ} (np : Primitive x z 0)
    (e : y^2=2*(x^4-p*z^4)) (hp : p%8 = 1) (q : ℕ) (hq : q.Prime) (d : (q:ℤ) ∣ y) :
    IsSquare (q : ZMod p) := by
  by_cases h2 : q = 2
  · subst q
    have := (Fact.out : p.Prime).two_le
    simpa using (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (.inl hp)
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) h2).mpr
  have h : (y:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d
  have n : (2:ZMod q) ≠ 0 := by simpa using ZMod.prime_ne_zero q 2 h2
  have E : (y:ZMod q)^2=2*(x^4-(p:ZMod q)*z^4) := by simpa using congrArg (Int.castRingHom (ZMod q)) e
  rw [h,zero_pow (by decide : 2 ≠ 0),eq_comm,mul_eq_zero,or_iff_right n,sub_eq_zero] at E
  have nz : (z:ZMod q) ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 4 ≠ 0),mul_zero] at E
    exact np q hq ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (eq_zero_of_pow_eq_zero E),
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h0,dvd_zero _⟩
  refine ⟨(x:ZMod q)^2/z^2,?_⟩
  rw [← sq,div_pow,← pow_mul,← pow_mul,show 2*2=4 by decide,E,mul_div_cancel_right₀ _ (pow_ne_zero 4 nz)]

theorem productSquare {x z y : ℤ} (np : Primitive x z 0)
    (e : y^2=2*(x^4-p*z^4)) (hp : p%8 = 1) : IsSquare (y:ZMod p) := by
  by_cases h : y=0
  · simp [h]
  have hs : IsSquare ((y.natAbs:ℤ):ZMod p) := by
    have sq (l : List ℕ) (hl : ∀ q ∈ l, q.Prime ∧ (q:ℤ) ∣ y) :
        IsSquare (l.prod : ZMod p) := by
      induction l with
      | nil => simp
      | cons q l ih =>
        rw [List.prod_cons,Nat.cast_mul]
        obtain ⟨hq,d⟩ := hl q List.mem_cons_self
        exact (splitFactors np e hp q hq d).mul (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
    rw [Int.cast_natCast]
    have k := sq y.natAbs.primeFactorsList (fun q hq => ⟨Nat.prime_of_mem_primeFactorsList hq,
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hq)⟩)
    rwa [Nat.prod_primeFactorsList (by simpa using h)] at k
  rw [Int.natCast_natAbs] at hs
  rcases le_total 0 y with h0|h0
  · rwa [abs_of_nonneg h0] at hs
  rw [abs_of_nonpos h0,Int.cast_neg] at hs
  simpa using ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)).mul hs

theorem empty (hp : Exceptional p) : ¬Quartic p ℚ := by
  intro h
  obtain ⟨x,z,y,np,e⟩ := primitive h
  obtain ⟨h8,hpow⟩ := hp
  have pp := (Fact.out : p.Prime).two_le
  have n2 : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 (by omega)
  have xn := notAtPrime np e (by omega)
  have E : (y:ZMod p)^2=2*(x^4-(p:ZMod p)*z^4) := by simpa using congrArg (Int.castRingHom (ZMod p)) e
  rw [ZMod.natCast_self,zero_mul,sub_zero] at E
  obtain ⟨u,hu⟩ := productSquare np e h8
  rw [hu,← sq,← pow_mul,show 2*2=4 by decide] at E
  have un : u ≠ 0 := fun h0 => mul_ne_zero n2 (pow_ne_zero 4 xn) (by rw [← E,h0]; simp)
  have w := congrArg (fun t : ZMod p => t^((p-1)/4)) E
  rw [mul_pow,← pow_mul,← pow_mul,show 4*((p-1)/4)=p-1 by omega,
    ZMod.pow_card_sub_one_eq_one un,ZMod.pow_card_sub_one_eq_one xn,hpow,mul_one] at w
  exact n2 (by linear_combination w)

end Lind

end K3HassePrincipleAndAllOrderFibrations
