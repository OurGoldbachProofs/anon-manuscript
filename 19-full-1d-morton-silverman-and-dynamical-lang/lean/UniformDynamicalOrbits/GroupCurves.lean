import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.GroupCurves

/-- Two generators in separate coordinates, the two-term case of the
finite-rank linear equation bound. -/
def RankTwoBound (K : Type*) [Field K] (B : ℕ) : Prop :=
  ∀ (u v c e : K), u ≠ 0 → v ≠ 0 → c ≠ 0 → e ≠ 0 →
  ∀ S : Finset (K × K), (∀ z ∈ S, (∃ m n : ℕ, z = (u^m,v^n)) ∧
    c*z.1 + e*z.2 = 1) → S.card ≤ B

theorem affineSlice {K : Type*} [Field K] {B : ℕ} (ess : RankTwoBound K B)
    {u v c e b : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (iu : Function.Injective (fun m : ℕ => u^m))
    (iv : Function.Injective (fun n : ℕ => v^n))
    (hc : c ≠ 0) (he : e ≠ 0) (hb : b ≠ 0)
    (I : Finset (ℕ × ℕ)) (eqn : ∀ t ∈ I, c*u^t.1 + e*v^t.2 = b) :
    I.card ≤ B := by
  classical
  let code (t : ℕ × ℕ) := (u^t.1, v^t.2)
  have hi : Function.Injective code := by
    intro i j h
    exact Prod.ext (iu (congrArg Prod.fst h)) (iv (congrArg Prod.snd h))
  rw [← Finset.card_image_of_injective I hi]
  apply ess u v (c/b) (e/b) hu hv (div_ne_zero hc hb) (div_ne_zero he hb)
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨⟨t.1, t.2, rfl⟩, ?_⟩
  dsimp [code]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eqn _ ht, div_self hb]

theorem sharedMultiplier {K : Type*} [Field K] {u v c e : K}
    {i j r s : ℕ} (hu : u ≠ 0) (hc : c ≠ 0)
    (first : c*u^i = e*v^j) (last : c*u^(i+r) = e*v^(j+s)) : u^r = v^s := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← first] at last
  exact mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero _ hu)) last

theorem orderedTimes {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i j k l : ℕ} (h : i < k)
    (e : a * p^i = b * q^j) (f : a * p^k = b * q^l) : j < l := by
  by_contra! ht
  have h₁ := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hp h) ha
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le ht) hb.le
  linarith

/-- A homomorphism respecting the subgroup and taking one point of the
translate back into it preserves the entire translate. -/
theorem stabilizeCoset {G : Type*} [AddCommGroup G] (u : G →+ G)
    (H : AddSubgroup G) (z a : G) (hH : ∀ y ∈ H, u y ∈ H)
    (ha : a - z ∈ H) (hua : u a - z ∈ H) {x : G} (hx : x - z ∈ H) :
    u x - z ∈ H := by
  have h : x-a ∈ H := by simpa using H.sub_mem hx ha
  have hs := H.add_mem (hH _ h) hua
  simpa [map_sub] using hs

/-- A nonzero order strictly smaller than the covering prime forces
total ramification in a Kummer extension. -/
theorem kummerIndex {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p)
    (he : 0 < e) (hcap : e ≤ p) (law : p ∣ e*m) : e = p := by
  rcases hp.dvd_mul.mp law with h | h
  · exact le_antisymm hcap (Nat.le_of_dvd he h)
  · exact False.elim (hlt.not_ge (Nat.le_of_dvd hm h))

theorem kummerGenus {p g : ℕ} (hp : 5 ≤ p)
    (rh : 3 * (p-1) + 2 ≤ 2*g + 2*p) : 2 ≤ g := by omega

theorem threePunctures {p g : ℕ} (hp : 5 ≤ p)
    (base : ℤ) (hb : -2 ≤ base)
    (rh : (p : ℤ)*base + 3*(p-1) ≤ 2*(g : ℤ)-2) : 2 ≤ g := by
  have hl := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg p)
  omega

end UniformDynamicalOrbits.GroupCurves

#print axioms UniformDynamicalOrbits.GroupCurves.affineSlice
#print axioms UniformDynamicalOrbits.GroupCurves.sharedMultiplier
#print axioms UniformDynamicalOrbits.GroupCurves.orderedTimes
#print axioms UniformDynamicalOrbits.GroupCurves.stabilizeCoset
#print axioms UniformDynamicalOrbits.GroupCurves.kummerIndex
#print axioms UniformDynamicalOrbits.GroupCurves.kummerGenus
#print axioms UniformDynamicalOrbits.GroupCurves.threePunctures
