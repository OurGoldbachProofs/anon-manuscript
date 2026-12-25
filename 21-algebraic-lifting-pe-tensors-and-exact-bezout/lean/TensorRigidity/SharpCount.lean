import TensorRigidity.SharpSupport
import TensorRigidity.PointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Sharp
open Matrix LinearMap Module

open TensorRigidity.Pencil TensorRigidity.Separate Finset
open scoped Classical

/-- A per-stratum estimate with all ambient dimensions left free, so that
it applies also to the projected families used for nonzero centres. -/
def StratumBound (K : Type) [Field K] [Fintype K] (p e : ℕ) : Prop :=
  ∀ {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    (j : J) (_hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (_hf : ∀ y, HasForm (U y + B) y) (_hs : ∀ y, CommonSupport (U y + B))
    {E : Type} [Fintype E] (y : ι → E → K)
    (_hy : Function.Injective fun t => fun i => y i t)
    (_hn : ∀ t, (fun i => y i t) ≠ 0) {s b : ℕ} (u : Fin s) (_hu : u.val = 0)
    (_hr : ∀ t, (U (fun i => y i t) + B).rank = s)
    (_hb : ∀ t, (flattenTwo (peel j (U (fun i => y i t) + B))).rank = b),
    Fintype.card E ≤ (s + Fintype.card ι * Chart.powerBound K s b).choose s *
      (Chart.cost (Fintype.card K) s b * Fintype.card K ^ (s*s))

/-- The first rank s ranges from 1 to r. The two-slot rank b ranges
from 0 to s². -/
abbrev Indices (r : ℕ) := Σ i : Fin r, Fin ((i.val + 1) * (i.val + 1) + 1)

def sharpSum (K : Type) [Field K] [Fintype K] (r n : ℕ) :=
  1 + ∑ a : Indices r,
    let s := a.1.val + 1
    let b := a.2.val
    (s + n * Chart.powerBound K s b).choose s *
      (Chart.cost (Fintype.card K) s b * Fintype.card K ^ (s*s))

def sharpFactor (K : Type) [Field K] [Fintype K] (r : ℕ) :=
  1 + ∑ a : Indices r,
    let s := a.1.val + 1
    let b := a.2.val
    (s + Chart.powerBound K s b) ^ s *
      (Chart.cost (Fintype.card K) s b * Fintype.card K ^ (s*s))

theorem sharpSum_mono (K : Type) [Field K] [Fintype K] (r : ℕ) {n m : ℕ} (h : m ≤ n) :
    sharpSum K r m ≤ sharpSum K r n := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro a _
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))

theorem sharpSum_degree (K : Type) [Field K] [Fintype K] (r n : ℕ) :
    sharpSum K r n ≤ sharpFactor K r * max n 1 ^ r := by
  have hn : 0 < max n 1 := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  unfold sharpSum sharpFactor
  rw [add_mul, one_mul, sum_mul]
  apply Nat.add_le_add (Nat.one_le_pow r _ hn)
  apply sum_le_sum
  intro a _
  let s := a.1.val + 1
  let b := a.2.val
  let D := Chart.powerBound K s b
  have h : s + n * D ≤ (s + D) * max n 1 := by
    rw [add_mul, mul_comm D]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hn) (Nat.mul_le_mul_right D (le_max_left _ _))
  have hc : (s + n * D).choose s ≤ (s + D) ^ s * max n 1 ^ r := by
    refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left h s).trans ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn a.1.isLt)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  exact le_of_eq (mul_right_comm _ _ _)

variable {K ι J : Type} [Field K] [Fintype K] [Fintype ι] [Fintype J]
  [DecidableEq J] {p e : ℕ} [ExpChar K p]

theorem affine_sharp_sum (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, CommonSupport (U y + B)) (r : ℕ) :
    Nat.card {y // (U y + B).rank ≤ r} ≤ sharpSum K r (Fintype.card ι) := by
  let S := {y // (U y + B).rank ≤ r}
  let A (t : S) := U t.val + B
  let R (t : S) := (flattenTwo (peel j (A t))).rank
  have pos (t : S) (ht : t.val ≠ 0) : 0 < (A t).rank := by
    let g := (iterateFrobeniusEquiv K p e).symm
    let w : ι → K := fun i => g (t.val i)
    have h : w ∈ LinearMap.range (peel j (A t)).mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Minor.form_support _ _ _ _ (peel_form j _ _ (hf _) hd)
    let v : LinearMap.range (peel j (A t)).mulVecLin := ⟨w,h⟩
    have hn : v ≠ 0 := by
      intro he
      apply ht
      funext i
      apply g.injective
      rw [Pi.zero_apply, map_zero]
      exact congrFun (congrArg Subtype.val he) i
    rw [← peel_rank j]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hn⟩
  have hR (t : S) : R t ≤ (A t).rank * (A t).rank :=
    two_slot_rank_le _ (peel_rank j _) (hs t.val j)
  let tag (t : S) : Option (Indices r) :=
    if h : t.val = 0 then none else some
      ⟨⟨(A t).rank - 1, by have := pos t h; have ht : (A t).rank ≤ r := t.property; omega⟩,
       ⟨R t, by
         change R t < ((A t).rank - 1 + 1) * ((A t).rank - 1 + 1) + 1
         rw [Nat.sub_add_cancel (pos t h)]
         exact Nat.lt_succ_of_le (hR t)⟩⟩
  let F (a) := {t // tag t = a}
  have hz : Fintype.card (F none) ≤ 1 := by
    have h (v : F none) : v.val.val = 0 := by
      by_contra h
      have e := v.property
      simp [tag, h] at e
    apply Fintype.card_le_one_iff.mpr
    exact fun v z => Subtype.ext (Subtype.ext ((h v).trans (h z).symm))
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv tag),
    Fintype.card_sigma, Fintype.sum_option]
  apply Nat.add_le_add hz
  apply sum_le_sum
  intro a _
  have h (v : F (some a)) : v.val.val ≠ 0 ∧ (A v.val).rank = a.1.val+1 ∧
      R v.val = a.2.val := by
    have e : tag v.val = some a := v.property
    unfold tag at e
    split at e
    · contradiction
    · rename_i hn
      have h₁ := congrArg (fun b : Indices r => b.1.val) (Option.some.inj e)
      have h₂ := congrArg (fun b : Indices r => b.2.val) (Option.some.inj e)
      exact ⟨hn, (Nat.sub_add_cancel (pos _ hn)).symm.trans (congrArg (· + 1) h₁), h₂⟩
  exact H j hd U B hf hs (fun i (v : F (some a)) => v.val.val i)
    (fun _ _ e => Subtype.ext (Subtype.ext e)) (fun v => (h v).1)
    (0 : Fin (a.1.val+1)) rfl (fun v => (h v).2.1) (fun v => (h v).2.2)

theorem all_centers_sharp_sum (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (T : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (hf : ∀ y, HasForm (T y) y)
    (hs : ∀ y, TransitiveSlots (T y)) (D : Matrix ι (J → ι) K) (r : ℕ) :
    Nat.card {y // (T y - D).rank ≤ r} ≤
      Fintype.card K ^ r * sharpSum K r (Fintype.card ι) := by
  apply arbitrary_center hd T hf hs _ D
  intro k hk U B h₁ h₂
  have h := affine_sharp_sum H j hd U B h₁ (fun v => common_of_transitive _ (h₂ v)) r
  rw [Fintype.card_fin] at h
  exact h.trans (sharpSum_mono K r hk)

theorem affine_sharp (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, CommonSupport (U y + B)) (r : ℕ) :
    Nat.card {y // (U y + B).rank ≤ r} ≤ sharpFactor K r * max (Fintype.card ι) 1 ^ r :=
  (affine_sharp_sum H j hd U B hf hs r).trans (sharpSum_degree K r _)

theorem all_centers_sharp (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (T : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (hf : ∀ y, HasForm (T y) y)
    (hs : ∀ y, TransitiveSlots (T y)) (D : Matrix ι (J → ι) K) (r : ℕ) :
    Nat.card {y // (T y - D).rank ≤ r} ≤
      Fintype.card K ^ r * (sharpFactor K r * max (Fintype.card ι) 1 ^ r) :=
  (all_centers_sharp_sum H j hd T hf hs D r).trans
    (Nat.mul_le_mul_left _ (sharpSum_degree K r _))

theorem affine_sharp_positive (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, CommonSupport (U y + B)) (r : ℕ)
    (hn : 0 < Fintype.card ι) :
    Nat.card {y // (U y + B).rank ≤ r} ≤ sharpFactor K r * (Fintype.card ι) ^ r := by
  simpa only [Nat.max_eq_left hn] using affine_sharp H j hd U B hf hs r

theorem all_centers_sharp_positive (H : StratumBound K p e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (T : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (hf : ∀ y, HasForm (T y) y)
    (hs : ∀ y, TransitiveSlots (T y)) (D : Matrix ι (J → ι) K) (r : ℕ)
    (hn : 0 < Fintype.card ι) :
    Nat.card {y // (T y - D).rank ≤ r} ≤
      (Fintype.card K ^ r * sharpFactor K r) * (Fintype.card ι) ^ r := by
  rw [mul_assoc]
  simpa only [Nat.max_eq_left hn] using all_centers_sharp H j hd T hf hs D r

end TensorRigidity.Sharp
