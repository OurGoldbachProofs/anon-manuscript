import K3HassePrincipleAndAllOrderFibrations.KhfLindScale
import K3HassePrincipleAndAllOrderFibrations.KhfLocalRadicals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Lind
variable {p q c : ℕ} [Fact q.Prime]

def Cover (p c m : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ z ≠ 0) ∧ 2*y^2=(c*x^m)^4-p*(z^m)^4

theorem rational {m : ℕ} (hc : c ≠ 0) (h : Cover p c m ℚ) : Quartic p ℚ := by
  obtain ⟨x,y,z,n,e⟩ := h
  have nc : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  exact ⟨c*x^m,y,z^m,n.imp (fun t => mul_ne_zero nc (pow_ne_zero _ t)) (pow_ne_zero _),e⟩

theorem infinity {K : Type*} [Field K] [CharZero K] (p c m : ℕ) (hm : m ≠ 0) {a : K} (h : a^2=2) :
    Cover p c m K := by
  refine ⟨1,c^2*a/2,0,Or.inl one_ne_zero,?_⟩
  rw [zero_pow hm,one_pow]
  linear_combination (c:K)^4/2*h

theorem rootOdd {d : ℕ} (hd : Odd d) {a : ZMod q} (e : a^d=1) (k : ℕ) :
    ∃ t : ZMod q, t^(2^k) = a := by
  obtain ⟨j,hj⟩ := hd
  have w (x : ZMod q) (h : x^d=1) : (x^(j+1))^2=x := by
    rw [← pow_mul,show (j+1)*2=d+1 by omega,pow_succ,h,one_mul]
  induction k generalizing a with
  | zero => exact ⟨a,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (a := a^(j+1)) (by rw [← pow_mul,mul_comm,pow_mul,e,one_pow])
    exact ⟨t,by rw [pow_succ,pow_mul,ht,w a e]⟩

theorem signRoot (n : ℕ) (h : ¬ IsSquare (2:ZMod q)) {a : ZMod q}
    (ha : a ≠ 0) (sq : IsSquare a) :
    ∃ t : ZMod q, t^(4*2^n) = a ∨ t^(4*2^n) = -a := by
  have hq : q%8=3 ∨ q%8=5 := by
    rw [FiniteField.isSquare_two_iff,ZMod.card] at h
    tauto
  have e := (ZMod.euler_criterion q ha).mp sq
  rw [show 4*2^n=2^(n+2) by rw [pow_add]; ring]
  rcases hq with hq|hq
  · obtain ⟨t,ht⟩ := rootOdd (Nat.odd_iff.mpr (by omega)) e (n+2)
    exact ⟨t,.inl ht⟩
  have odd : Odd (q/4) := Nat.odd_iff.mpr (by omega)
  rw [show q/2=q/4*2 by omega,pow_mul] at e
  rcases sq_eq_one_iff.mp e with h1|h1
  · obtain ⟨t,ht⟩ := rootOdd odd h1 (n+2)
    exact ⟨t,.inl ht⟩
  obtain ⟨t,ht⟩ := rootOdd odd (a := -a) (by rw [odd.neg_pow,h1,neg_neg]) (n+2)
  exact ⟨t,.inr ht⟩

theorem henselBinomial {a b : ℤ_[q]} (m : ℕ) (t : ZMod q)
    (hm : (m:ZMod q) ≠ 0) (ha : PadicInt.toZMod a ≠ 0) (ht : t ≠ 0)
    (e : PadicInt.toZMod a*t^m=PadicInt.toZMod b) :
    ∃ u : ℚ_[q], (a:ℚ_[q])*u^m=b := by
  let f : Polynomial ℤ_[q] := Polynomial.C a * Polynomial.X^m - Polynomial.C b
  let x : ℤ_[q] := t.val
  have hd : Polynomial.aeval x (Polynomial.derivative f) = a*m*x^(m-1) := by
    simp [f,Polynomial.derivative_pow]; ring
  have hf (y : ℤ_[q]) : Polynomial.aeval y f = a*y^m-b := by simp [f]
  have h : IsUnit (a*m*x^(m-1)) := by
    by_contra hn
    exact mul_ne_zero (mul_ne_zero ha hm) (pow_ne_zero _ ht)
      (by simpa [x] using Ternary.mod_zero.mpr hn)
  have k : PadicInt.toZMod (a*x^m-b)=0 := by simp [x,e]
  obtain ⟨z,hz,_⟩ := hensels_lemma (F := f) (a := x) (by
    rw [hf,hd,PadicInt.isUnit_iff.mp h,one_pow]; exact PadicInt.not_isUnit_iff.mp (Ternary.mod_zero.mp k))
  exact ⟨z,by rw [← PadicInt.coe_pow,← PadicInt.coe_mul,sub_eq_zero.mp ((hf z).symm.trans hz)]⟩

theorem squareLift (hp : q ≠ 2) {a : ℤ_[q]} (n : PadicInt.toZMod a ≠ 0)
    (h : IsSquare (PadicInt.toZMod a)) : ∃ z : ℚ_[q], z^2 = (a:ℚ_[q]) := by
  obtain ⟨z,hz⟩ := Surface.root_unit hp n h
  exact ⟨z,by rw [← PadicInt.coe_pow,hz]⟩

theorem oddPlace [Fact p.Prime] (h8 : p%8=1) (hq : q ≠ 2)
    (good : (c:ZMod q) ≠ 0 ∨ IsSquare (2:ZMod q) ∨ IsSquare ((-2:ZMod q)*p))
    (n d : ℕ) (od : Odd d) : Cover (p^(d^2)) (c^(d^2)) (2^n*d) ℚ_[q] := by
  have d0 : d ≠ 0 := by have := Nat.odd_iff.mp od; omega
  have od2 : Odd (d^2) := od.pow
  have scale (x : ℚ_[q]) :
      ((↑(c^(d^2):ℕ):ℚ_[q])*(x^d)^(2^n*d))^4=((c*x^(2^n))^4)^(d^2) := by
    rw [Nat.cast_pow,← pow_mul x,show d*(2^n*d)=2^n*(d^2) by ring,pow_mul x,
      ← mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (d^2)]
  
  have n2 : (2:ZMod q) ≠ 0 := by simpa using ZMod.prime_ne_zero q 2 hq
  by_cases ht : IsSquare (2:ZMod q)
  · obtain ⟨t,he⟩ := squareLift hq (a := 2) (by rwa [map_ofNat]) (by rwa [map_ofNat])
    rw [show ((2:ℤ_[q]):ℚ_[q])=2 by rw [← PadicInt.Coe.ringHom_apply,map_ofNat]] at he
    exact infinity _ _ _ (by positivity) he
  have ne : q ≠ p := by
    intro he
    subst p
    exact ht ((ZMod.exists_sq_eq_two_iff hq).mpr (.inl h8))
  have np := ZMod.prime_ne_zero q p ne
  by_cases h : IsSquare ((-2:ZMod q)*p)
  · obtain ⟨t,e⟩ := squareLift hq (a := -2*p) (by simp [map_ofNat,n2,np])
      (by simpa only [map_mul,map_natCast,map_neg,map_ofNat] using h)
    have he : t^2=-2*(p:ℚ_[q]) := by simpa only [← PadicInt.Coe.ringHom_apply,map_mul,
      map_neg,map_ofNat,map_natCast] using e
    obtain ⟨j,hj⟩ := od2
    refine ⟨0,t*p^j/2,1,by simp,?_⟩
    rw [zero_pow (by positivity : 2^n*d ≠ 0),one_pow,Nat.cast_pow p,hj,pow_succ (p:ℚ_[q]),mul_comm 2 j,pow_mul]
    linear_combination ((p:ℚ_[q])^j)^2*he/2
  have nc := good.resolve_right (not_or.mpr ⟨ht,h⟩)
  have sp : IsSquare (-(p:ZMod q)) := by
    obtain ⟨u,hu⟩ := Surface.nonsquare_mul ht h
    exact ⟨u/2,by field_simp; linear_combination hu⟩
  have sqr : IsSquare (-(p:ZMod q)/c^4) := sp.div
    ⟨(c:ZMod q)^2,by ring⟩
  obtain ⟨t,r⟩ := signRoot n ht (div_ne_zero (neg_ne_zero.mpr np) (pow_ne_zero _ nc)) sqr
  have mt : ((4*2^n:ℕ):ZMod q) ≠ 0 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,show (4:ZMod q)=2*2 by ring]
    exact mul_ne_zero (mul_ne_zero n2 n2) (pow_ne_zero _ n2)
  have c4 : PadicInt.toZMod ((c:ℤ_[q])^4) ≠ 0 := by simp [nc]
  have lift (b : ℤ_[q]) (nb : PadicInt.toZMod b ≠ 0)
      (e : t^(4*2^n) = PadicInt.toZMod b / c^4) :
      ∃ x : ℚ_[q], (c*x^(2^n))^4 = (b:ℚ_[q]) := by
    have nt : t ≠ 0 := fun z => div_ne_zero nb (pow_ne_zero 4 nc)
      (by rw [← e,z,zero_pow (by positivity : 4*2^n ≠ 0)])
    obtain ⟨x,hx⟩ := henselBinomial _ t mt c4 nt (b := b) (by
      rw [map_pow,map_natCast,e,mul_div_cancel₀ _ (pow_ne_zero 4 nc)])
    exact ⟨x,by simpa [mul_pow,← pow_mul,Nat.mul_comm 4] using hx⟩
  rcases r with r|r
  · obtain ⟨x,hx⟩ := lift (-p) (by simp [np]) (by simpa using r)
    obtain ⟨y,hy⟩ := squareLift hq (a := -p) (by simp [np]) (by simpa using sp)
    refine ⟨x^d,y^(d^2),1,by simp,?_⟩
    rw [scale,hx,← pow_mul y,Nat.mul_comm (d^2) 2,pow_mul y,hy,one_pow,one_pow,
      ← PadicInt.Coe.ringHom_apply,map_neg,map_natCast,od2.neg_pow,Nat.cast_pow]; ring
  obtain ⟨x,hx⟩ := lift p (by simpa using np) (by simpa [neg_div] using r)
  exact ⟨x^d,0,1,by simp,by rw [scale,hx,← PadicInt.Coe.ringHom_apply,map_natCast,Nat.cast_pow]; ring⟩
end Lind

end K3HassePrincipleAndAllOrderFibrations
