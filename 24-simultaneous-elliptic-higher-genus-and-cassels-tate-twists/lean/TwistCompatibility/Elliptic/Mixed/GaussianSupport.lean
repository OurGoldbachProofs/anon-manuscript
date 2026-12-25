import TwistCompatibility.Elliptic.Mixed.Candidates
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian
open UniqueFactorizationMonoid

local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

def j : GaussianInt := ⟨0,1⟩
def π₂ : GaussianInt := 1+j

theorem ramification : π₂^2 = 2*j ∧ j^2 = -1 := by
  constructor <;> decide +kernel

/-- Even exponents away from the Gaussian prime over two. -/
def supported (a : GaussianInt) : Prop :=
  ∀ q, q ≠ normalize π₂ → 2 ∣ (normalizedFactors a).count q

theorem remove_pair {a : GaussianInt} (h : supported a) :
    ∃ b : GaussianInt, (normalizedFactors a).prod = b^2 ∨
      (normalizedFactors a).prod = normalize π₂ * b^2 := by
  let m := normalizedFactors a
  let p := normalize π₂
  by_cases hp : 2 ∣ m.count p
  · obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count m (k := 2)
      (fun q _ => if he : q = p then he.symm ▸ hp else h q he)
    exact ⟨s.prod,.inl ((congrArg Multiset.prod hs).trans (Multiset.prod_nsmul s 2))⟩
  have hm : p ∈ m := Multiset.count_pos.mp (by omega)
  have he (q : GaussianInt) (_ : q ∈ m.erase p) : 2 ∣ (m.erase p).count q := by
    by_cases ht : q = p
    · rw [ht,Multiset.count_erase_self]
      omega
    rw [Multiset.count_erase_of_ne ht]
    exact h q ht
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (m.erase p) he
  refine ⟨s.prod,.inr ?_⟩
  change m.prod = p * s.prod^2
  rw [← Multiset.cons_erase hm,Multiset.prod_cons,hs,Multiset.prod_nsmul]

theorem factorization {a : GaussianInt} (ha : a ≠ 0) (h : supported a) :
    ∃ (b : GaussianInt) (u : GaussianIntˣ) (e : F),
      a = ↑u * (if e = 0 then 1 else π₂) * b^2 := by
  obtain ⟨u,hu⟩ := prod_normalizedFactors ha
  obtain ⟨b,hb|hb⟩ := remove_pair h
  · exact ⟨b,u,0,by rw [← hu,hb,ite_eq_left rfl,mul_one,mul_comm]⟩
  obtain ⟨v,hv⟩ := associated_normalize π₂
  refine ⟨b,u*v,1,?_⟩
  rw [← hu,hb,← hv,Units.val_mul,ite_eq_right one_ne_zero]
  ring

theorem four_units {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = j ∨ u = -j := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) u).mpr hu
  rw [Zsqrtd.norm_def] at h
  have hx : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
  have hy : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
  have ht : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have hs : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases ht with ht|ht|ht <;> rcases hs with hs|hs|hs <;>
    norm_num [ht,hs] at h <;> simp [Zsqrtd.ext_iff,j,ht,hs]

def completion : GaussianInt →+* K where
  toFun z := ⟨z.re,z.im⟩
  map_add' := by intros; ext <;> simp
  map_zero' := by ext <;> simp
  map_one' := by ext <;> norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_mul' := by intros; ext <;> simp

theorem unit_image {u : GaussianInt} (hu : IsUnit u) :
    ∃ (e : F) (z : K), completion u = (if e = 0 then 1 else i)*z^2 := by
  have he : completion j = i := by ext <;> simp [completion,j,i]
  rcases four_units hu with rfl|rfl|rfl|rfl
  · exact ⟨0,1,by simp⟩
  · exact ⟨0,i,by simp [i_squared]⟩
  · exact ⟨1,1,by simp [he]⟩
  · exact ⟨1,i,by simp [he,i_squared]⟩

theorem candidate {a : GaussianInt} (ha : a ≠ 0) (h : supported a) :
    ∃ (x : V) (z : K), completion a = rep x * z^2 := by
  obtain ⟨b,u,e,rfl⟩ := factorization ha h
  obtain ⟨f,t,ht⟩ := unit_image u.isUnit
  have hp : completion π₂ = 1+i := by rw [π₂,map_add,map_one]; ext <;> simp [completion,j,i]
  refine ⟨(f,e),t*completion b,?_⟩
  rw [map_mul,map_mul,map_pow,ht,apply_ite completion,map_one,hp]
  unfold rep
  dsimp only
  ring

theorem prime_over_two : Prime π₂ := by
  have hn : π₂.norm.natAbs = 2 := by decide +kernel
  rw [← irreducible_iff_prime,irreducible_iff]
  refine ⟨fun h => ?_,fun a b h => ?_⟩
  · rw [Zsqrtd.norm_eq_one_iff.mpr h] at hn
    contradiction
  rw [h,Zsqrtd.norm_mul,Int.natAbs_mul] at hn
  rcases Nat.prime_two.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,hn.symm⟩ with h|h
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp h)
  · rw [h] at hn
    exact .inr (Zsqrtd.norm_eq_one_iff.mp (by omega))

def evenAway (a : GaussianInt) := ∀ q : GaussianInt, Prime q → ¬ q ∣ 2 →
    2 ∣ multiplicity q a

theorem supported_of_even {a : GaussianInt} (he : evenAway a) : supported a := by
  intro q hq
  by_cases h : q ∈ normalizedFactors a
  · have hp := prime_of_normalized_factor q h
    have hn := normalize_normalized_factor q h
    have ht : ¬ q ∣ 2 := by
      intro hd
      have hd' : q ∣ π₂^2 := ramification.1.symm ▸ dvd_mul_of_dvd_left hd j
      have hc := hp.irreducible.associated_of_dvd prime_over_two.irreducible
        (hp.dvd_of_dvd_pow hd')
      exact hq (hn.symm.trans (normalize_eq_normalize hc.dvd hc.symm.dvd))
    simpa only [multiplicity_eq_count_normalizedFactors hp.irreducible,hn] using he q hp ht
  rw [Multiset.count_eq_zero.mpr h]
  exact dvd_zero _

local instance : Fact (∀ a : ℚ_[2], a^2 ≠ -1 + 0*a) :=
  ⟨fun a => by simpa using no_root a⟩

/-- Clear denominators by a square. A test on a Gaussian fraction a/b is
therefore a test on the integral product ab. -/
theorem fraction_candidates {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : evenAway (a*b)) :
    ∃ (x : V) (z : K), z ≠ 0 ∧ completion a / completion b = rep x * z^2 := by
  have hinj : Function.Injective completion := by
    intro r s h
    have h₁ := congrArg QuadraticAlgebra.re h
    have h₂ := congrArg QuadraticAlgebra.im h
    exact Zsqrtd.ext (by simpa [completion] using h₁) (by simpa [completion] using h₂)
  have h₁ := (map_ne_zero_iff completion hinj).mpr ha
  have h₂ := (map_ne_zero_iff completion hinj).mpr hb
  obtain ⟨x,z,hz⟩ := candidate (mul_ne_zero ha hb) (supported_of_even he)
  rw [map_mul] at hz
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
    exact mul_ne_zero h₁ h₂ hz
  refine ⟨x,z/completion b,div_ne_zero hn h₂,?_⟩
  rw [div_pow,← mul_div_assoc,← hz]
  field_simp

end TwistCompatibility.Elliptic.Mixed.Gaussian
