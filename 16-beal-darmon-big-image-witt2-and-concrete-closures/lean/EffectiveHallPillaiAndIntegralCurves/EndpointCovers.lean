import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.EndpointCovers

/-- One factor of the interior term also divides an endpoint. -/
def covers (x k : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < k →
    ∃ p : ℕ, 1 < p ∧ p ∣ x+i ∧ (p ∣ x ∨ p ∣ x+k)

def witness (i : ℕ) : ℕ :=
  if i % 2 = 0 then 2 else
  if i % 3 = 0 then 3 else
  if i = 1 ∨ i = 11 then 5 else
  if i = 7 then 7 else if i = 13 then 13 else 11

theorem offsets (i : ℕ) (hi : 0 < i) (hk : i < 16) :
    1 < witness i ∧ witness i ∣ 30030 ∧ witness i ∣ 2184+i ∧
    (witness i ∣ 2184 ∨ witness i ∣ 2184+16) := by
  interval_cases i <;> decide

theorem infinitelyMany (n : ℕ) : covers (2184+30030*n) 16 := by
  intro i hi hk
  obtain ⟨hp,ht,ha,hb⟩ := offsets i hi hk
  have hm : witness i ∣ 30030*n := dvd_mul_of_dvd_left ht _
  refine ⟨witness i, hp, ?_, ?_⟩
  · rw [Nat.add_right_comm]
    exact Nat.dvd_add ha hm
  · rcases hb with h | h
    · exact Or.inl (Nat.dvd_add h hm)
    · right
      rw [Nat.add_right_comm]
      exact Nat.dvd_add h hm

theorem concrete : covers 2184 16 := infinitelyMany 0

theorem noCutoff (N : ℕ) : ∃ x, N < x ∧ covers x 16 :=
  ⟨2184 + 30030*N, by omega, infinitelyMany N⟩

theorem twoTerms (x : ℕ) (hx : 0 < x) (he : 2 ∣ x)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x+2 → p = 2) :
    x < x*(x+2) ∧ ∀ p : ℕ, p.Prime →
      (p ∣ x*(x+2) ↔ p ∣ x) ∧ (p ∣ x*(x+2)+1 ↔ p ∣ x+1) := by
  refine ⟨by nlinarith, ?_⟩
  intro p hp
  rw [show x*(x+2)+1 = (x+1)^2 by ring, hp.dvd_mul]
  exact ⟨⟨fun h => h.elim id (fun w => (hs p hp w).symm ▸ he), Or.inl⟩,
    hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩

theorem powerExample (n : ℕ) :
    ∃ x : ℕ, n < x ∧ x < x*(x+2) ∧ ∀ p : ℕ, p.Prime →
      (p ∣ x*(x+2) ↔ p ∣ x) ∧ (p ∣ x*(x+2)+1 ↔ p ∣ x+1) := by
  let x := 2^(n+2) - 2
  have hg : n+2 < 2^(n+2) := Nat.lt_two_pow_self
  have h : x+2 = 2^(n+2) := by unfold x; omega
  refine ⟨x, by omega, twoTerms x (by omega) ?_ ?_⟩
  · exact (Nat.dvd_add_iff_left (dvd_refl 2)).mpr
      (h ▸ dvd_pow (dvd_refl 2) (by omega) : 2 ∣ x+2)
  · intro p hp hpx
    rw [h] at hpx
    exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpx) |>.resolve_left hp.ne_one

end EffectiveHallPillaiAndIntegralCurves.EndpointCovers

#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.offsets
#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.infinitelyMany
#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.concrete
#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.noCutoff
#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.twoTerms
#print axioms EffectiveHallPillaiAndIntegralCurves.EndpointCovers.powerExample
