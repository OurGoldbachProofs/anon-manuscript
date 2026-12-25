import TwistCompatibility.Genus2.Local.StarValued

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Family
local notation "𝔹" => ZMod 2

namespace Affine

variable {K : Type} [Field K] {s : Symbols K} {I : Pairs} {n : Fin 3 → ℕ}
    {c : RootData} {a : 𝔹} (P : Affine s I n c a)

theorem parity_normalized : ∑ k, ((s.ord (P.z k)).toNat : 𝔹) = 0 := by
  obtain ⟨b,hb⟩ := P.uniform_shift
  have hv := P.parity
  simp only [hb,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hv
  grind

theorem close_pair (k j : Fin 6) (hk : 0 < (s.ord (P.z k)).toNat)
    (hj : 0 < (s.ord (P.z j)).toNat) (hne : k ≠ j) :
    pairIndex k ∈ I ∧ pairIndex k = pairIndex j := by
  have hf := P.occupied (k := k) (by omega)
  have hg := P.occupied (k := j) (by omega)
  have ht := s.triangle _ _ (P.away k) (P.away j) (P.distinct _ _ hf hg hne)
  by_contra hh
  rw [P.differences _ _ hf hg hne,ite_eq_right hh] at ht
  omega

def level (i : Fin 3) : ℕ :=
  min (s.ord (P.z (left i))).toNat (s.ord (P.z (right i))).toNat

theorem level_bound (i : Fin 3) (hi : i ∈ I) : P.level i ≤ P.e * n i := by
  have hl := P.active hi _ (pair_indices i).1
  have hr := P.active hi _ (pair_indices i).2
  have ht := s.triangle _ _ (P.away _) (P.away _) (P.distinct _ _ hl hr (left_ne_right i))
  rw [(P.ord_pair hi).1,← Nat.cast_mul] at ht
  unfold level
  omega

theorem equal_sign (i : Fin 3) (hi : i ∈ I) (hd : P.level i < P.e * n i) :
    s.sign (P.z (left i)) = s.sign (P.z (right i)) := by
  have hl := P.active hi _ (pair_indices i).1
  have hr := P.active hi _ (pair_indices i).2
  have he := P.distinct _ _ hl hr (left_ne_right i)
  unfold level at hd
  rcases lt_or_ge (s.ord (P.z (left i))) (↑(P.e * n i : ℕ) : ℤ) with ht|ht
  · exact (s.very_close (P.away _) he (by rw [(P.ord_pair hi).1,← Nat.cast_mul]; exact ht)).2.symm
  · exact (s.very_close (P.away _) (Ne.symm he)
      (by rw [(P.ord_pair hi).2,← Nat.cast_mul]; omega)).2

theorem outer_sign (i : Fin 3) (hi : i ∈ I) (ht : 0 < P.level i) (k : Fin 6)
    (hl : k ≠ left i) (hr : k ≠ right i) : s.sign (P.z k) = (P.f : 𝔹) * c k (left i) := by
  have hf := P.active hi _ (pair_indices i).1
  by_cases hk : P.finiteLeaf k
  · have he : pairIndex k ≠ pairIndex (left i) := by
      rw [(pair_indices i).1,ne_eq,pair_fiber]
      exact not_or.mpr ⟨hl,hr⟩
    have h₀ : s.ord (P.z k - P.z (left i)) = 0 := by
      rw [P.differences _ _ hk hf hl,ite_eq_right (fun h => he h.2)]
    have h₁ : s.ord (P.z k - P.z (left i)) < s.ord (P.z (left i)) := by
      unfold level at ht
      omega
    have hz : P.z (left i) ≠ 0 := P.away _
    have hm : s.ord (-P.z (left i)) = s.ord (P.z (left i)) := by
      have h' := s.ord_mul _ _ (neg_ne_zero.mpr hz) (neg_ne_zero.mpr hz)
      rw [neg_mul_neg,s.ord_mul _ _ hz hz] at h'
      omega
    have hs := s.perturb _ _ (sub_ne_zero.mpr (P.distinct _ _ hk hf hl)) (neg_ne_zero.mpr hz)
      (h₁.trans_eq hm.symm)
    rw [sub_neg_eq_add,sub_add_cancel] at hs
    exact hs.2.trans (P.distinct_sign _ _ hk hf he)
  · unfold finiteLeaf at hk
    push Not at hk
    rw [hk.2,P.pole_factor hk.1,s.sign_one,P.pole_sign hk.1 _ (hf hk.1),mul_zero]

/-- The signed root factors of any affine point away from the branch locus
produce a profile. The only valuation inputs are the pair depths. -/
def profile : Point I n c a where
  e := P.e
  f := P.f
  pos_e := P.pos_e
  pos_f := P.pos_f
  m := fun k => (s.ord (P.z k)).toNat
  u := fun k => s.sign (P.z k)
  w := P.w
  productVal := P.parity_normalized
  productUnit :=
    (s.square_product P.away P.coeff_ne P.equation P.coeff_unit).2.trans P.coeff_sign
  close := P.close_pair
  depth := P.level_bound
  shallow := P.equal_sign
  outer := P.outer_sign

def rawVal : Word := fun k => (P.f : 𝔹) * s.ord (P.z k)

def rawUnit : Word := fun k => (P.e : 𝔹) * s.sign (P.z k) + P.w * s.ord (P.z k)

theorem profile_faithful :
    ∃ b : 𝔹, ∀ k, P.rawVal k = P.profile.valWord.val k + P.f * b ∧
      P.rawUnit k = P.profile.signs k + P.w * b := by
  obtain ⟨b,hb⟩ := P.uniform_shift
  refine ⟨b,fun k => ?_⟩
  simp only [rawVal,rawUnit,Point.valWord,Point.signs,profile,hb,mul_add,add_assoc]
  exact ⟨trivial,trivial⟩

end Affine
end TwistCompatibility.Genus2.Local.Star
