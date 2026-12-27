import K3HassePrincipleAndAllOrderFibrations.KhfHigher

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Lind
variable {p c m d : ℕ}

theorem powerStep {R : Type*} [CommRing R] {x y b : R}
    (e : x=y+b) (a : (y+b)^8=y^8) (h : b*y^8=b) (k : ℕ) :
    x^(8*k+1)=y^(8*k+1)+b := by
  subst x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 8*(k+1)+1=8*k+1+8 by omega,pow_add,pow_add y,ih,a,add_mul,h]

theorem exponent (od : Odd d) : ∃ k : ℕ, d^2=8*k+1 := by
  obtain ⟨j,rfl⟩ := od
  rcases Nat.even_or_odd j with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨2*t^2+t,by ring⟩
  · exact ⟨2*t^2+3*t+1,by ring⟩

set_option maxHeartbeats 3000000 in
theorem dyadicPowers (hp : p%8=1) (od : Odd d) (h : Scale p c) :
    ∃ y : ℚ_[2], 2*y^2=(↑(c^(d^2):ℕ):ℚ_[2])^4-↑(p^(d^2):ℕ) := by
  obtain ⟨k,hk⟩ := exponent od
  apply binaryLift
  rcases h.2.2.2 with e|e
  · left
    have t : ∀ u : ZMod 256, u.val%8=1 → (u+32)^8=u^8 ∧ 32*u^8=32 := by decide +kernel
    obtain ⟨a,b⟩ := t p (by rw [ZMod.val_natCast]; omega)
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,Nat.mul_comm (d^2),pow_mul,hk]
    exact powerStep e a b k
  right
  have t : ∀ u : ZMod 64, u.val%8=1 → (u+8)^8=u^8 ∧ 8*u^8=8 := by decide +kernel
  obtain ⟨a,b⟩ := t p (by rw [ZMod.val_natCast]; omega)
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,Nat.mul_comm (d^2),pow_mul,hk]
  exact powerStep e a b k

theorem project [Fact p.Prime] (od : Odd d) (hc : c ≠ 0)
    (h : Cover (p^(d^2)) (c^(d^2)) m ℚ) : Quartic p ℚ := by
  obtain ⟨x,y,z,n,e⟩ := rational (pow_ne_zero _ hc) h
  obtain ⟨k,hk⟩ := exponent od
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨x,y,p^(2*k)*z,n.imp_right (mul_ne_zero (pow_ne_zero _ nz)),?_⟩
  rw [e,Nat.cast_pow,hk,pow_succ (p:ℚ),mul_pow,← pow_mul,show 2*k*4=8*k by ring]
  ring

def Failure (p c m : ℕ) : Prop :=
  Cover p c m ℝ ∧ (∀ q : ℕ, ∀ [Fact q.Prime], Cover p c m ℚ_[q]) ∧ ¬Cover p c m ℚ

theorem every [Fact p.Prime] (hp : Exceptional p) (h : Scale p c)
    (n : ℕ) (od : Odd d) : Failure (p^(d^2)) (c^(d^2)) (2^n*d) := by
  have nd : d ≠ 0 := by have := Nat.odd_iff.mp od; omega
  refine ⟨infinity _ _ _ (by positivity) (Real.sq_sqrt (by norm_num)),?_,
      fun H => empty hp (project od h.1.ne_zero H)⟩
  intro q hq
  by_cases h2 : q=2
  · subst q
    obtain ⟨y,hy⟩ := dyadicPowers hp.1 od h
    exact ⟨1,y,1,by simp,by simpa using hy⟩
  apply oddPlace hp.1 h2
  · by_cases e : q=c
    · subst q; exact .inr (atScale hp.1 h)
    have : Fact c.Prime := ⟨h.1⟩
    exact .inl (ZMod.prime_ne_zero q c e)
  · exact od

theorem allGenera (m B : ℕ) (hm : 0 < m) :
    ∃ p > B, p.Prime ∧ Exceptional p ∧ ∀ H : ℕ, ∃ c > H, Scale p c ∧
      ∃ n d : ℕ, Odd d ∧ m=2^n*d ∧ Failure (p^(d^2)) (c^(d^2)) m := by
  obtain ⟨p,gt,hp,e⟩ := unbounded B
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,gt,hp,e,?_⟩
  intro H
  obtain ⟨c,g,h⟩ := scales e.1 H
  obtain ⟨n,d,od,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  exact ⟨c,g,h,n,d,od,rfl,every e h n od⟩

theorem test17 : Exceptional 17 := by unfold Exceptional; decide +kernel
theorem test41 : Exceptional 41 := by unfold Exceptional; decide +kernel

local instance primeA : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance primeB : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem reichardt : Quartic 17 ℝ ∧ (∀ q : ℕ, ∀ [Fact q.Prime], Quartic 17 ℚ_[q]) ∧
    ¬Quartic 17 ℚ := by
  refine ⟨⟨3,4*Real.sqrt 2,1,by norm_num,?_⟩,?_,empty test17⟩
  · rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  intro q hq
  by_cases he : q=2
  · subst q
    obtain ⟨y,h⟩ := binaryLift (c := 11) (p := 17) (Or.inl (by decide +kernel))
    exact ⟨11,y,1,by simp,by simpa using h⟩
  have h := oddPlace (p := 17) (c := 1) test17.1 he (Or.inl (by simp)) 0 1 (by decide)
  simpa [Cover,Quartic] using h

theorem rawWall : ∀ x y z : ZMod 13, 2*y^2=x^12-17*z^12 → x=0 ∧ y=0 ∧ z=0 := by
  decide +kernel


theorem examples (n : ℕ) {d : ℕ} (od : Odd d) :
    Failure (17^(d^2)) (7243^(d^2)) (2^n*d) ∧ Failure (41^(d^2)) (1723^(d^2)) (2^n*d) :=
  ⟨every test17 (by exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) n od,
    every test41 (by exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) n od⟩

theorem smooth {K : Type*} [Field K] [CharZero K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (m : ℕ) (hm : 0 < m) (x z : K) (n : x ≠ 0 ∨ z ≠ 0) :
    a*(↑(4*m:ℕ):K)*x^(4*m-1) ≠ 0 ∨ -b*(↑(4*m:ℕ):K)*z^(4*m-1) ≠ 0 := by
  have pos : (↑(4*m:ℕ):K) ≠ 0 := by exact_mod_cast (show 4*m ≠ 0 by omega)
  exact n.imp (fun u => mul_ne_zero (mul_ne_zero ha pos) (pow_ne_zero _ u))
    (fun v => mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) pos) (pow_ne_zero _ v))
end Lind
end K3HassePrincipleAndAllOrderFibrations
