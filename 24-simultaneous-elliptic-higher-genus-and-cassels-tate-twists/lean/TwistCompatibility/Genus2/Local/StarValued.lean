import TwistCompatibility.Genus2.Local.StarClassification

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Family
local notation "𝔹" => ZMod 2

/-- Atomic laws used for a normalized additive valuation and the residue sign of
the unit part. Values at zero are never used. -/
structure Symbols (K : Type) [Field K] where
  ord : K → ℤ
  sign : K → 𝔹
  ord_mul : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  sign_mul : ∀ x y, x ≠ 0 → y ≠ 0 → sign (x*y) = sign x + sign y
  triangle : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → min (ord x) (ord y) ≤ ord (x-y)
  perturb : ∀ x y, x ≠ 0 → y ≠ 0 → ord x < ord y →
    ord (x-y) = ord x ∧ sign (x-y) = sign x

namespace Symbols

variable {K : Type} [Field K] (s : Symbols K)

theorem ord_one : s.ord 1 = 0 := by
  have h := s.ord_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem sign_one : s.sign 1 = 0 := by
  have h := s.sign_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul,CharTwo.add_self_eq_zero] at h
  exact h

theorem ord_prod (z : Fin 6 → K) (hz : ∀ k, z k ≠ 0) (T : Finset (Fin 6)) :
    s.ord (∏ k ∈ T, z k) = ∑ k ∈ T, s.ord (z k) := by
  induction T using Finset.induction_on with
  | empty => simp [s.ord_one]
  | @insert k T hk ih =>
    rw [Finset.prod_insert hk,Finset.sum_insert hk,
      s.ord_mul _ _ (hz k) (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j)),ih]

theorem sign_prod (z : Fin 6 → K) (hz : ∀ k, z k ≠ 0) (T : Finset (Fin 6)) :
    s.sign (∏ k ∈ T, z k) = ∑ k ∈ T, s.sign (z k) := by
  induction T using Finset.induction_on with
  | empty => simp [s.sign_one]
  | @insert k T hk ih =>
    rw [Finset.prod_insert hk,Finset.sum_insert hk,
      s.sign_mul _ _ (hz k) (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j)),ih]

theorem square_product {z : Fin 6 → K} (hz : ∀ k, z k ≠ 0) {D y : K} (hd : D ≠ 0)
    (he : y^2 = D * ∏ k, z k) (hu : s.ord D = 0) :
    (∑ k, (s.ord (z k) : 𝔹)) = 0 ∧ (∑ k, s.sign (z k)) = s.sign D := by
  have hn : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,zero_pow (by decide : 2 ≠ 0)] at he
    exact mul_ne_zero hd hn he.symm
  rw [pow_two] at he
  constructor
  · have h := congrArg s.ord he
    rw [s.ord_mul _ _ hy hy,s.ord_mul _ _ hd hn,s.ord_prod z hz,hu,zero_add] at h
    rw [← Int.cast_sum,← h,Int.cast_add,CharTwo.add_self_eq_zero]
  · have h := congrArg s.sign he
    rw [s.sign_mul _ _ hy hy,s.sign_mul _ _ hd hn,s.sign_prod z hz,CharTwo.add_self_eq_zero] at h
    exact (CharTwo.add_eq_zero.mp h.symm).symm

theorem very_close {x y : K} (hx : x ≠ 0) (hxy : x ≠ y) (h : s.ord x < s.ord (x-y)) :
    s.ord y = s.ord x ∧ s.sign y = s.sign x := by
  simpa only [sub_sub_cancel] using s.perturb x (x-y) hx (sub_ne_zero.mpr hxy) h

end Symbols

/-- A single-center chart in an extension of indices (e,f).
z k denotes x − aₖ, padded by 1 at the pole of the quintic.
The differences z k − z j are the root differences aⱼ − aₖ. -/
structure Affine {K : Type} [Field K] (s : Symbols K) (I : Pairs) (n : Fin 3 → ℕ)
    (c : RootData) (a : 𝔹) where
  e : ℕ
  f : ℕ
  pos_e : 0 < e
  pos_f : 0 < f
  w : 𝔹
  pole : Bool
  single : pole = true → 2 ∉ I
  z : Fin 6 → K
  pole_factor : pole = true → z 5 = 1
  pole_sign : pole = true → quintic c
  distinct : ∀ k j, (pole = true → k ≠ 5) → (pole = true → j ≠ 5) → k ≠ j → z k ≠ z j
  differences : ∀ k j, (pole = true → k ≠ 5) → (pole = true → j ≠ 5) → k ≠ j →
    s.ord (z k - z j) =
      if pairIndex k ∈ I ∧ pairIndex k = pairIndex j then (e : ℤ) * n (pairIndex k) else 0
  distinct_sign : ∀ k j, (pole = true → k ≠ 5) → (pole = true → j ≠ 5) →
    pairIndex k ≠ pairIndex j → s.sign (z k - z j) = (f : 𝔹) * c k j
  D : K
  y : K
  away : ∀ k, z k ≠ 0
  coeff_ne : D ≠ 0
  coeff_unit : s.ord D = 0
  coeff_sign : s.sign D = (f : 𝔹) * a
  equation : y^2 = D * ∏ k, z k

namespace Affine

variable {K : Type} [Field K] {s : Symbols K} {I : Pairs} {n : Fin 3 → ℕ}
    {c : RootData} {a : 𝔹} (P : Affine s I n c a)

def finiteLeaf (k : Fin 6) : Prop := P.pole = true → k ≠ 5

theorem occupied {k : Fin 6} (hk : s.ord (P.z k) ≠ 0) : P.finiteLeaf k := by
  intro hp he
  rw [he,P.pole_factor hp,s.ord_one] at hk
  exact hk rfl

theorem active {i : Fin 3} (hi : i ∈ I) (k : Fin 6) (hk : pairIndex k = i) :
    P.finiteLeaf k := by
  intro hp he
  apply P.single hp
  subst k
  rw [← hk] at hi
  exact hi

theorem ord_pair {i : Fin 3} (hi : i ∈ I) :
    s.ord (P.z (left i) - P.z (right i)) = (P.e : ℤ) * n i ∧
    s.ord (P.z (right i) - P.z (left i)) = (P.e : ℤ) * n i := by
  have hl := P.active hi _ (pair_indices i).1
  have hr := P.active hi _ (pair_indices i).2
  rw [P.differences _ _ hl hr (left_ne_right i),
    P.differences _ _ hr hl (Ne.symm (left_ne_right i))]
  simp [(pair_indices i).1,(pair_indices i).2,hi]

theorem all_negative {k : Fin 6} (hk : s.ord (P.z k) < 0) (j : Fin 6) (hj : P.finiteLeaf j) :
    s.ord (P.z j) = s.ord (P.z k) := by
  by_cases he : k = j
  · rw [he]
  have hf := P.occupied hk.ne
  have hd : 0 ≤ s.ord (P.z k - P.z j) := by
    rw [P.differences k j hf hj he]
    split <;> positivity
  exact (s.very_close (P.away k) (P.distinct _ _ hf hj he) (hk.trans_le hd)).1

theorem parity : ∑ k, (s.ord (P.z k) : 𝔹) = 0 :=
  (s.square_product P.away P.coeff_ne P.equation P.coeff_unit).1

theorem uniform_shift :
    ∃ b : 𝔹, ∀ k, (s.ord (P.z k) : 𝔹) = ((s.ord (P.z k)).toNat : 𝔹) + b := by
  by_cases h : ∀ k, 0 ≤ s.ord (P.z k)
  · exact ⟨0,fun k => by rw [add_zero,← Int.cast_natCast,Int.toNat_of_nonneg (h k)]⟩
  push Not at h
  obtain ⟨k,hk⟩ := h
  have he (j : Fin 6) (hj : P.finiteLeaf j) :
      ((s.ord (P.z j)).toNat : 𝔹) = 0 := by
    rw [P.all_negative hk j hj,Int.toNat_of_nonpos hk.le,Nat.cast_zero]
  cases hp : P.pole
  · have hall (j : Fin 6) : P.finiteLeaf j := by simp [finiteLeaf,hp]
    exact ⟨s.ord (P.z k),fun j => by rw [he j (hall j),zero_add,P.all_negative hk j (hall j)]⟩
  · have hsum := P.parity
    rw [Fin.sum_univ_six,P.pole_factor hp,s.ord_one,
      P.all_negative hk 0 (by intro; decide),P.all_negative hk 1 (by intro; decide),
      P.all_negative hk 2 (by intro; decide),P.all_negative hk 3 (by intro; decide),
      P.all_negative hk 4 (by intro; decide),Int.cast_zero] at hsum
    have hz : (s.ord (P.z k) : 𝔹) = 0 := by grind
    refine ⟨0,fun j => ?_⟩
    by_cases hj : j = 5
    · simp [hj,P.pole_factor hp,s.ord_one]
    have hf : P.finiteLeaf j := fun _ => hj
    rw [he j hf,P.all_negative hk j hf,hz,zero_add]

end Affine
end TwistCompatibility.Genus2.Local.Star
