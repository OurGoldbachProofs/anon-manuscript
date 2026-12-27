import UniformFaltingsCHMAndHigherRankChabauty.UfcQuotients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial

def locus (a b : ℤ) : Set (ℚ × ℚ) :=
  {p | p.2^2 = p.1^3 + a*p.1^2 + b*p.1 + 1}

def tangent (a b : ℤ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let m := (3*p.1^2 + 2*a*p.1 + b)/(2*p.2)
  let t := m^2 - a - 2*p.1
  (t,m*(p.1-t)-p.2)

theorem tangentOn {x y : ℚ} {a b : ℤ} (h : (x,y) ∈ locus a b) (hy : y ≠ 0) :
    tangent a b (x,y) ∈ locus a b ∧
    (tangent a b (x,y)).1 = ((x^2-b)^2 - 4*(2*x+a))/(4*(x^3+a*x^2+b*x+1)) := by
  change y^2 = x^3 + a*x^2 + b*x + 1 at h
  let m := (3*x^2 + 2*a*x + b)/(2*y)
  have hs : 2*m*y = 3*x^2 + 2*a*x + b := by unfold m; field_simp
  let t := m^2 - a - 2*x
  change (m*(x-t)-y)^2 = t^3 + a*t^2 + b*t + 1 ∧ t = _
  constructor
  · unfold t
    linear_combination h + (m^2 - a - 3*x)*hs
  · rw [← h]
    unfold t m
    field_simp
    linear_combination -(16*a + 32*x)*h

def Depth (n : ℕ) (x : ℚ) : Prop :=
  ∃ p q : ℤ, Odd p ∧ q ≠ 0 ∧ (2 : ℤ)^(n+1) ∣ q ∧ x = (p : ℚ) / q

theorem depthBound {n : ℕ} {x : ℚ} (h : Depth n x) : n < x.den := by
  obtain ⟨p,q,hp,hq,hd,hx⟩ := h
  have hc : IsCoprime (2 : ℤ) p :=
    Int.prime_two.coprime_iff_not_dvd.mpr (by rw [← even_iff_two_dvd]; exact Int.not_even_iff_odd.mpr hp)
  have he : (x.den : ℤ)*p = x.num*q := by
    have hf : (x.den : ℚ) * ((p : ℚ)/q) = x.num := by rw [← hx,x.den_mul_eq_num]
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    field_simp at hf
    rw [mul_comm x.num]
    exact_mod_cast hf
  have h2 : (2 : ℤ)^(n+1) ∣ (x.den : ℤ) :=
    hc.pow_left.dvd_of_dvd_mul_right (he.symm ▸ hd.mul_left x.num)
  have h3 : 2^(n+1) ∣ x.den := by exact_mod_cast h2
  exact lt_of_lt_of_le (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self) (Nat.le_of_dvd x.pos h3)

theorem depthStep {n : ℕ} {x y : ℚ} {a b : ℤ} (h : (x,y) ∈ locus a b)
    (hd : Depth n x) :
    tangent a b (x,y) ∈ locus a b ∧ Depth (n+1) (tangent a b (x,y)).1 := by
  obtain ⟨p,q,hp,hq,hd,hx⟩ := hd
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hv : Even q := even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (by omega : n+1 ≠ 0)) hd)
  let f := p^3 + a*p^2*q + b*p*q^2 + q^3
  have hf : Odd f := ((hp.pow.add_even (hv.mul_left _)).add_even
    ((hv.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left _)).add_even (hv.pow_of_ne_zero (by decide))
  have hn : f ≠ 0 := by intro h0; rw [h0,Int.odd_iff] at hf; norm_num at hf
  have hn' : (f : ℚ) ≠ 0 := by exact_mod_cast hn
  have he : x^3 + a*x^2 + b*x + 1 = (f : ℚ) / q^3 := by
    unfold f
    rw [hx]
    push_cast
    field_simp
  have hy : y ≠ 0 := by
    change y^2 = _ at h
    intro h0
    apply div_ne_zero hn' (pow_ne_zero 3 hq')
    rw [← he,← h,h0]
    norm_num
  obtain ⟨h1,h2⟩ := tangentOn h hy
  refine ⟨h1, (p^2-b*q^2)^2 - 4*(2*p+a*q)*q^3, 4*q*f,
    (hp.pow.sub_even ((hv.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left _)).pow.sub_even
      ((hv.pow_of_ne_zero (by decide : 3 ≠ 0)).mul_left _), mul_ne_zero (mul_ne_zero (by decide) hq) hn, ?_, ?_⟩
  · obtain ⟨d,hd'⟩ := hd
    exact ⟨2*d*f, by rw [hd',pow_succ _ (n+1)]; ring⟩
  · rw [h2,he,hx]
    push_cast
    field_simp

theorem unboundedOrbit {a b : ℤ} {P : ℚ × ℚ} (h : P ∈ locus a b) (h0 : Depth 0 P.1)
    (n : ℕ) : (tangent a b)^[n] P ∈ locus a b ∧ Depth n ((tangent a b)^[n] P).1 := by
  induction n with
  | zero => exact ⟨h,h0⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact depthStep ih.1 ih.2

theorem orbitInfinite {a b : ℤ} {P : ℚ × ℚ} (h : P ∈ locus a b) (h0 : Depth 0 P.1) :
    (Set.range (fun n : ℕ => (tangent a b)^[n] P)).Infinite := by
  intro hf
  obtain ⟨p,hp⟩ := hf.exists_maximalFor (fun q => q.1.den) _ ⟨P,0,rfl⟩
  have hi := depthBound (unboundedOrbit h h0 p.1.den).2
  exact hi.not_ge (hp.2 (show (tangent a b)^[p.1.den] P ∈ _ from ⟨p.1.den,rfl⟩) hi.le)

theorem genusOneInfinite : (locus 0 2).Infinite := by
  have h : ((-7/16,-13/64) : ℚ × ℚ) ∈ locus 0 2 := by norm_num [locus]
  have h0 : Depth 0 ((-7/16) : ℚ) := ⟨-7,16,by decide,by decide,by decide,by norm_num⟩
  apply (orbitInfinite h h0).mono
  rintro _ ⟨n,rfl⟩
  exact (unboundedOrbit h h0 n).1

theorem genusZeroInfinite : (Set.univ : Set (Option ℚ)).Infinite :=
  (Set.infinite_range_of_injective (f := @some ℚ) (fun _ _ h => Option.some.inj h)).mono
    (Set.subset_univ _)

end Ufc
