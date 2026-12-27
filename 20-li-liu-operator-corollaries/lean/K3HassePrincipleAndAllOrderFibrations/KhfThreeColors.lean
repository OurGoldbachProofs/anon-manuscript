import K3HassePrincipleAndAllOrderFibrations.KhfCubicLocalGood
import K3HassePrincipleAndAllOrderFibrations.KhfLocalRadicals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Selmer
open Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The three factors detect repeated cubic characters among 1, t and 1-t. -/
theorem rainbow {m : ℕ} (hm : p-1 = 3*m) :
    ∃ t : ZMod p, t ≠ 0 ∧ 1-t ≠ 0 ∧ t^m ≠ 1 ∧ (1-t)^m ≠ 1 ∧ t^m ≠ (1-t)^m := by
  have hp := (Fact.out : p.Prime).two_le
  have pos : m ≠ 0 := by omega
  let A := (X : (ZMod p)[X])^m
  let B := (1 - (X : (ZMod p)[X]))^m
  let f := (A-1)*(B-1)*(A-B)
  have nA : A - 1 ≠ 0 := fun e => by
    simpa [A,zero_pow pos] using congrArg (eval 0) e
  have nB : B - 1 ≠ 0 := fun e => by
    simpa [B,zero_pow pos] using congrArg (eval 1) e
  have nAB : A - B ≠ 0 := fun e => by
    simpa [A,B,zero_pow pos] using congrArg (eval 0) e
  have da : A.natDegree ≤ m := (natDegree_X_pow m).le
  have db : B.natDegree ≤ m := natDegree_pow_le.trans (by
    simpa using Nat.mul_le_mul_left m (natDegree_sub_le (1 : (ZMod p)[X]) X))
  have df : f.natDegree < p := by
    have h : f.natDegree ≤ (m+m)+m :=
      natDegree_mul_le.trans (add_le_add
        (natDegree_mul_le.trans (add_le_add
          ((natDegree_sub_le A 1).trans (max_le da (by simp)))
          ((natDegree_sub_le B 1).trans (max_le db (by simp)))))
        ((natDegree_sub_le A B).trans (max_le da db)))
    omega
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card f
    (mul_ne_zero (mul_ne_zero nA nB) nAB) (by simpa [Cardinal.mk_fintype,ZMod.card] using df)
  simp only [f,A,B,eval_mul,eval_sub,eval_pow,eval_one,eval_X,ne_eq,mul_eq_zero,
    sub_eq_zero,not_or] at ht
  exact ⟨t,fun h => ht.1.2 (by simp [h]),fun h => ht.1.1 (by simp [sub_eq_zero.mp h |>.symm]),
    ht.1.1,ht.1.2,ht.2⟩

theorem ratio {g : (ZMod p)ˣ} {i j : ℕ} (h : i%3 = j%3) :
    ∃ w : ZMod p, (g : ZMod p)^i = g.val^j * w^3 := by
  have aux (n : ℕ) : g.val^n = g.val^(n%3)*(g.val^(n/3))^3 := by
    rw [← pow_mul,← pow_add,Nat.mul_comm (n/3),Nat.mod_add_div]
  refine ⟨g.val^(i/3)/g.val^(j/3),?_⟩
  rw [aux i,aux j,h,div_pow]
  field_simp [g.ne_zero]

theorem affine {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ u v : ZMod p, a+b*u^3+c*v^3=0) ∨ (∃ v : ZMod p, b+c*v^3=0) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have gen (x : ZMod p) (hx : x ≠ 0) : ∃ i : ℕ, g.val^i = x := by
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff ..).mp (hg (Units.mk0 x hx))
    exact ⟨n, by simpa using congrArg Units.val hn⟩
  obtain ⟨i,hi⟩ := gen a ha
  obtain ⟨j,hj⟩ := gen b hb
  obtain ⟨k,hk⟩ := gen c hc
  have step (e : i%3 = j%3) : ∃ u v : ZMod p, a+b*u^3+c*v^3=0 := by
    obtain ⟨t,ht⟩ := ratio (g := g) e
    exact ⟨-t,0,by rw [← hi,← hj,ht]; ring⟩
  by_cases ab : i%3 = j%3
  · exact .inl (step ab)
  by_cases ac : i%3 = k%3
  · obtain ⟨t,ht⟩ := ratio (g := g) ac
    exact .inl ⟨0,-t,by rw [← hi,← hk,ht]; ring⟩
  by_cases bc : j%3 = k%3
  · obtain ⟨t,ht⟩ := ratio (g := g) bc
    exact .inr ⟨-t,by rw [← hj,← hk,ht]; ring⟩
  left
  have fg := ZMod.pow_card_sub_one_eq_one g.ne_zero
  by_cases hdiv : 3 ∣ p-1
  · obtain ⟨m,hm⟩ := hdiv
    obtain ⟨t,nt,ns,ht,hs,hd⟩ := rainbow hm
    obtain ⟨r,hr⟩ := gen (a*t) (mul_ne_zero ha nt)
    obtain ⟨s,hs'⟩ := gen (a*(1-t)) (mul_ne_zero ha ns)
    have same {l n : ℕ} (u : l%3 = n%3) : (g.val^l)^m = (g.val^n)^m := by
      obtain ⟨w,hw⟩ := ratio (g := g) u
      have wn : w ≠ 0 := by
        intro z
        simp [z] at hw
      rw [hw,mul_pow,← pow_mul w,← hm,ZMod.pow_card_sub_one_eq_one wn,mul_one]
    have ri : r%3 ≠ i%3 := fun e => ht (by
      have v := same e
      rw [hr,hi,mul_pow] at v
      exact mul_left_cancel₀ (pow_ne_zero m ha) (v.trans (mul_one _).symm))
    have si : s%3 ≠ i%3 := fun e => hs (by
      have v := same e
      rw [hs',hi,mul_pow] at v
      exact mul_left_cancel₀ (pow_ne_zero m ha) (v.trans (mul_one _).symm))
    have rs : r%3 ≠ s%3 := fun e => hd (by
      have v := same e
      rw [hr,hs',mul_pow,mul_pow] at v
      exact mul_left_cancel₀ (pow_ne_zero m ha) v)
    rcases (show r%3=j%3 ∧ s%3=k%3 ∨ s%3=j%3 ∧ r%3=k%3 by omega) with ⟨e,f⟩|⟨e,f⟩
    · obtain ⟨u,eu⟩ := ratio (g := g) e
      obtain ⟨v,ev⟩ := ratio (g := g) f
      rw [hr,hj] at eu
      rw [hs',hk] at ev
      exact ⟨-u,-v,by linear_combination eu + ev⟩
    · obtain ⟨u,eu⟩ := ratio (g := g) e
      obtain ⟨v,ev⟩ := ratio (g := g) f
      rw [hs',hj] at eu
      rw [hr,hk] at ev
      exact ⟨-u,-v,by linear_combination eu + ev⟩
  · obtain ⟨u,hu⟩ := (Family.exponents (ℓ := 3) i (p-1)).resolve_left hdiv
    obtain ⟨v,hv⟩ := (Family.exponents (ℓ := 3) j (p-1)).resolve_left hdiv
    obtain ⟨w,hw⟩ := ratio (g := g) (show (i+(p-1)*u.val)%3=(j+(p-1)*v.val)%3 by
      rw [Nat.mod_eq_zero_of_dvd hu,Nat.mod_eq_zero_of_dvd hv])
    rw [pow_add,pow_add,pow_mul,pow_mul,fg,one_pow,one_pow,mul_one,mul_one,hi,hj] at hw
    exact ⟨-w,0,by rw [hw]; ring⟩

end Selmer

end K3HassePrincipleAndAllOrderFibrations
