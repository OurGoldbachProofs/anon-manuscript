import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial UniqueFactorizationMonoid

section Field
variable {K : Type*} [Field K]

def cover (g h : K[X]) (x y d u v : K) : Prop :=
  d ≠ 0 ∧ g.eval x = d*u^2 ∧ h.eval x = d*v^2 ∧ y = d*u*v

theorem coveringCollection (g h : K[X]) (x y : K) :
    y^2 = (g*h).eval x ↔ ∃ d u v, cover g h x y d u v := by
  rw [eval_mul]
  constructor
  · intro he
    by_cases hg : g.eval x = 0
    · have hy : y = 0 := by simpa [hg] using he
      by_cases hh : h.eval x = 0
      · exact ⟨1,0,0,by simp [cover,hg,hh,hy]⟩
      · exact ⟨h.eval x,0,1,by simp [cover,hg,hh,hy]⟩
    · refine ⟨g.eval x,1,y/g.eval x,hg,by ring,?_,?_⟩
      · field_simp
        linear_combination -he
      · field_simp
  · rintro ⟨d,u,v,_,hu,hv,rfl⟩
    rw [hu,hv]
    ring

theorem deckPair {g h : K[X]} {x y d u v u' v' : K} (hs : (g*h).Separable)
    (ha : cover g h x y d u v) (hb : cover g h x y d u' v') :
    (u' = u ∧ v' = v) ∨ (u' = -u ∧ v' = -v) := by
  have h1 := mul_left_cancel₀ ha.1 (hb.2.1.symm.trans ha.2.1)
  have h2 := mul_left_cancel₀ ha.1 (hb.2.2.1.symm.trans ha.2.2.1)
  have hc := hb.2.2.2.symm.trans ha.2.2.2
  obtain ⟨a,b,h⟩ := hs.isCoprime
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hz
    have ht := congrArg (eval x) h
    simp [ha.2.1,ha.2.2.1,hz.1,hz.2] at ht
  rcases hne with hn|hn
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hu|hu
    · rw [hu] at hc
      exact .inl ⟨hu,mul_left_cancel₀ (mul_ne_zero ha.1 hn) hc⟩
    · rw [hu,mul_neg,neg_mul,← mul_neg] at hc
      exact .inr ⟨hu, neg_eq_iff_eq_neg.mp (mul_left_cancel₀ (mul_ne_zero ha.1 hn) hc)⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hv|hv
    · rw [hv] at hc
      exact .inl ⟨mul_left_cancel₀ ha.1 (mul_right_cancel₀ hn hc),hv⟩
    · rw [hv,mul_neg,← neg_mul,← mul_neg] at hc
      exact .inr ⟨neg_eq_iff_eq_neg.mp (mul_left_cancel₀ ha.1 (mul_right_cancel₀ hn hc)),hv⟩

theorem squareRootEtale [CharZero K] {g h : K[X]} {x y d u v : K}
    (hs : (g*h).Separable) (ha : cover g h x y d u v) :
    (2*d*u ≠ 0 ∧ g.eval x ≠ 0) ∨ (2*d*v ≠ 0 ∧ h.eval x ≠ 0) := by
  obtain ⟨a,b,h⟩ := hs.isCoprime
  have ht := congrArg (eval x) h
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      simp [ha.2.1,ha.2.2.1,hu,hv] at ht
    exact .inr ⟨mul_ne_zero (mul_ne_zero two_ne_zero ha.1) hv,
      by rw [ha.2.2.1]; exact mul_ne_zero ha.1 (pow_ne_zero 2 hv)⟩
  · exact .inl ⟨mul_ne_zero (mul_ne_zero two_ne_zero ha.1) hu,
      by rw [ha.2.1]; exact mul_ne_zero ha.1 (pow_ne_zero 2 hu)⟩

theorem infinityOrders {m n : ℕ} (h : m+n = 6) (hl : 2 ≤ m) (hu : m ≤ 4) :
    (Even m ∧ Even n) ↔ m ≠ 3 := by
  simp only [even_iff_two_dvd]
  omega

end Field

section Arithmetic
variable {R : Type*} [CommMonoidWithZero R] [Nontrivial R] [UniqueFactorizationMonoid R]

theorem commonTwist {G H Y : R} (hy : Y^2 = G*H) :
    ∃ d u v, Squarefree d ∧ G = d*u^2 ∧ H = d*v^2 ∧ Y = d*u*v := by
  by_cases hg : G = 0
  · obtain ⟨v,d,hv,hd⟩ := exists_sq_mul_squarefree H
    have h0 : Y = 0 := by simpa [hg] using hy
    exact ⟨d,0,v,hd,by simp [hg], by rw [mul_comm, hv], by simp [h0]⟩
  obtain ⟨u,d,hu,hd⟩ := exists_sq_mul_squarefree G
  have hn : u^2 ≠ 0 := left_ne_zero_of_mul (show u^2*d ≠ 0 by rwa [hu])
  have hdv : u^2 ∣ Y^2 := ⟨d*H, by rw [hy,← mul_assoc,hu]⟩
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd two_ne_zero).mp hdv
  rw [ht,mul_pow,← hu,mul_assoc] at hy
  have ht' := mul_left_cancel₀ hn hy
  have hdt : d ∣ t^2 := ⟨H,ht'⟩
  obtain ⟨v,hv⟩ := (hd.dvd_pow_iff_dvd two_ne_zero).mp hdt
  rw [hv,mul_pow,sq d,mul_assoc] at ht'
  exact ⟨d,u,v,hd, by rw [mul_comm, hu], (mul_left_cancel₀ hd.ne_zero ht').symm,
    by rw [ht,hv]; ac_rfl⟩

theorem finiteFactors [Subsingleton Rˣ] [NormalizationMonoid R] {c : R} (hc : c ≠ 0) :
    {d | Squarefree d ∧ d ∣ c}.Finite := by
  classical
  apply (((normalizedFactors c).powerset.toFinset.finite_toSet).image
    (fun s : Multiset R => s.prod)).subset
  rintro d ⟨hd,hdc⟩
  refine ⟨normalizedFactors d, ?_, associated_iff_eq.mp (prod_normalizedFactors hd.ne_zero)⟩
  exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
    ((dvd_iff_normalizedFactors_le_normalizedFactors hd.ne_zero hc).mp hdc))

end Arithmetic

theorem integralConductor {R : Type*} [CommRing R] {G H p q c d : R} {m n : ℕ}
    (hpq : IsCoprime p q) (hd : d ∣ G) (he : d ∣ H)
    (hu : ∃ a b, G*a + H*b = c*p^m)
    (hv : ∃ a b, G*a + H*b = c*q^n) : d ∣ c := by
  obtain ⟨a,b,h⟩ := hu
  obtain ⟨r,s,k⟩ := hv
  obtain ⟨i,j,hij⟩ := (show IsCoprime (p^m) (q^n) from hpq.pow)
  have h1 := dvd_add (hd.mul_right a) (he.mul_right b)
  have h2 := dvd_add (hd.mul_right r) (he.mul_right s)
  rw [h] at h1
  rw [k] at h2
  convert dvd_add (h1.mul_left i) (h2.mul_left j) using 1
  linear_combination -c * hij

theorem integerChoices {c : ℤ} (hc : c ≠ 0) : {d | Squarefree d ∧ d ∣ c}.Finite := by
  apply (Set.finite_Icc (- (c.natAbs : ℤ)) (c.natAbs : ℤ)).subset
  rintro d ⟨_,h⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natAbs_dvd_natAbs.mpr h)
  change _ ≤ d ∧ d ≤ _
  omega

theorem idealChoices {K : Type*} [Field K] [NumberField K]
    {c : Ideal (NumberField.RingOfIntegers K)} (hc : c ≠ 0) :
    {d | Squarefree d ∧ d ∣ c}.Finite := by
  classical
  exact finiteFactors hc

theorem resultantConductor {R : Type*} [CommRing R] (g h : R[X]) (x d : R)
    (hn : g.natDegree ≠ 0) (hg : d ∣ g.eval x) (hh : d ∣ h.eval x) :
    d ∣ g.resultant h := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant g h le_rfl le_rfl (.inl hn)
  have hf := congrArg (eval x) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at hf
  rw [← hf]
  exact dvd_add (hg.mul_right _) (hh.mul_right _)

end Ufc
