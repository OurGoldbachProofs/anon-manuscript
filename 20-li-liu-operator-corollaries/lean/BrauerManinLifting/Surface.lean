import BrauerManinLifting.Charts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Surface
open Charts

/-- Norm-residue rule for a unit, or no constraint on a zero residue. -/
def test {p : ℕ} (ram : Prop) (x : ZMod p) (e : ZMod 2) : Prop :=
  x ≠ 0 → (e = 0 ↔ (ram → IsSquare x))

/-- If the base numerator vanishes at a ramified place, first divide
both factors by M. This is possible even at the central residue disc. -/
def oddChart (m p : ℕ) (e : ZMod 2) : Prop :=
  ∃ u v : ZMod p, (u ≠ 0 ∨ v ≠ 0) ∧
    (p ∣ m → u = 0 → test True (3*v^2) e ∧ test True (-2*v^2) e) ∧
    (¬ p ∣ m ∨ u ≠ 0 →
      test (p ∣ m) (3*(m : ZMod p)*v^2-u^2) e ∧ test (p ∣ m) (u^2-2*(m : ZMod p)*v^2) e)

def twoChart (m : ℕ) (e : ZMod 2) : Prop :=
  ∃ u v : ZMod 8, primitive u v ∧ allows (3*(m : ZMod 8)*v^2-u^2) e ∧ allows (u^2-2*(m : ZMod 8)*v^2) e

def realChart (m : ℕ) (e : ZMod 2) : Prop :=
  ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    0 ≤ (3*(m : ℝ)*v^2-u^2)*(u^2-2*(m : ℝ)*v^2) ∧
    (0 < 3*(m : ℝ)*v^2-u^2 → e = 0) ∧ (0 < u^2-2*(m : ℝ)*v^2 → e = 0)

theorem prime_square {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1) :
    IsSquare (-1 : ZMod p) ∧ IsSquare (-2 : ZMod p) ∧ (-2 : ZMod p) ≠ 0 := by
  have h : p ≠ 2 := by omega
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mpr (by omega),
    (ZMod.exists_sq_eq_neg_two_iff h).mpr (.inl hp),neg_ne_zero.mpr ?_⟩
  have a := (Fact.out : p.Prime).two_le
  have ne : ¬ p ∣ 2 := fun t => by have := Nat.le_of_dvd (by decide : 0 < 2) t; omega
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ne

theorem odd_exact {p m : ℕ} [Fact p.Prime] (hm : p ∣ m → p % 8 = 1) (e : ZMod 2) :
    oddChart m p e ↔ e = 0 := by
  constructor
  · rintro ⟨u,v,pr,small,large⟩
    by_cases h : p ∣ m
    · obtain ⟨_,sq,nz⟩ := prime_square (hm h)
      by_cases z : u = 0
      · have ne := pr.resolve_left (not_not.mpr z)
        exact ((small h z).2 (mul_ne_zero nz (pow_ne_zero 2 ne))).mpr
          (fun _ => sq.mul (IsSquare.sq v))
      have b := (large (.inr z)).2
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,mul_zero,zero_mul,sub_zero] at b
      exact (b (pow_ne_zero 2 z)).mpr (fun _ => IsSquare.sq u)
    obtain ⟨a,b⟩ := large (.inl h)
    have g : 3*(m : ZMod p) + -2*m ≠ 0 := by
      rw [show 3*(m : ZMod p) + -2*m = m by ring]
      exact mt (ZMod.natCast_eq_zero_iff m p).mp h
    apply good _ _ u v e g pr
    · exact fun ne => (a ne).mpr (fun t => (h t).elim)
    intro ne
    rw [neg_mul,neg_mul,← sub_eq_add_neg] at ne
    exact (b ne).mpr (fun t => (h t).elim)
  rintro rfl
  refine ⟨1,0,.inl one_ne_zero,fun _ z => (one_ne_zero z).elim,fun _ => ?_⟩
  simpa [test] using (show p ∣ m → IsSquare (-1 : ZMod p) from
    fun h => (prime_square (hm h)).1)

theorem two_exact {m : ℕ} (h : (m : ZMod 8) = 1) (e : ZMod 2) :
    twoChart m e ↔ e = 1 := by
  constructor
  · rintro ⟨u,v,pr,a,b⟩
    exact classic_two _ _ _ _ h pr a b
  rintro rfl
  refine ⟨0,1,by simp [primitive],?_⟩
  rw [h]
  unfold allows
  decide

theorem real_exact {m : ℕ} (h : 0 < m) (e : ZMod 2) : realChart m e ↔ e = 0 := by
  have pos : (0 : ℝ) < m := by exact_mod_cast h
  constructor
  · rintro ⟨u,v,pr,hp,a,b⟩
    obtain ⟨s,t⟩ := classic_real m u v pos pr hp
    by_contra bad
    have ne : v ≠ 0 := by
      intro z
      have := pr.resolve_right (not_not.mpr z)
      rw [z] at s
      nlinarith [sq_pos_of_ne_zero this]
    linarith only [not_lt.mp (mt a bad),not_lt.mp (mt b bad),mul_pos pos (sq_pos_of_ne_zero ne)]
  rintro rfl
  refine ⟨Real.sqrt (5*m/2),1,.inr one_ne_zero,?_,fun _ => rfl,fun _ => rfl⟩
  rw [Real.sq_sqrt (by positivity)]
  apply mul_nonneg <;> linarith

def tables (m : ℕ) (a b : ZMod 2) (f : ℕ → ZMod 2) : Prop :=
  realChart m a ∧ twoChart m b ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → oddChart m p (f p)

theorem certificate {m : ℕ} (pos : 0 < m) (dy : (m : ZMod 8) = 1)
    (support : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) :
    tables m 0 1 (fun _ => 0) ∧
    ∀ a b f, tables m a b f → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      a + b + ∑ p ∈ S, f p = 1 := by
  have ev (p : ℕ) (hp : p.Prime) (e : ZMod 2) : oddChart m p e ↔ e = 0 := by
    let inst : Fact p.Prime := ⟨hp⟩
    exact odd_exact (support p hp) e
  refine ⟨⟨(real_exact pos _).mpr rfl,(two_exact dy _).mpr rfl,
    fun p hp _ => (ev p hp _).mpr rfl⟩,?_⟩
  rintro a b f ⟨ha,hb,hf⟩ S g
  have vanish : ∑ p ∈ S, f p = 0 := Finset.sum_eq_zero fun p hp =>
    (ev p (g p hp).1 _).mp (hf p (g p hp).1 (g p hp).2)
  rw [(real_exact pos _).mp ha,(two_exact dy _).mp hb,vanish,zero_add,add_zero]

theorem all_k (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 1) :
    let m := ∏ p ∈ S, p
    tables m 0 1 (fun _ => 0) ∧
    ∀ a b f, tables m a b f → ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      a + b + ∑ p ∈ T, f p = 1 := by
  apply certificate
  · exact Finset.prod_pos fun i hi => (h i hi).1.pos
  · rw [Nat.cast_prod]
    exact Finset.prod_eq_one fun i hi => by rw [← ZMod.natCast_mod,(h i hi).2,Nat.cast_one]
  intro p hp hit
  obtain ⟨i,hi,pr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hit
  exact ((h i hi).1.dvd_iff_eq hp.ne_one |>.mp pr) ▸ (h i hi).2

theorem iskovskikh :
    tables 1 0 1 (fun _ => 0) ∧
    ∀ a b f, tables 1 a b f → ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      a + b + ∑ p ∈ T, f p = 1 := by
  simpa using all_k ∅ (by simp)

end Surface

end BrauerManinLifting
