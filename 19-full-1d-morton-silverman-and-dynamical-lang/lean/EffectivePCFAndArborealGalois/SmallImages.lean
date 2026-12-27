import Mathlib
import EffectivePCFAndArborealGalois.SquareClassCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.SmallImages

export EffectivePCFAndArborealGalois.BinaryPortraits (W wreath mul_part mul_flip)
export EffectivePCFAndArborealGalois.PortraitCharacters (parity parity_one)
export EffectivePCFAndArborealGalois.PreimageAction (Ω Γ action portrait scalar scalar_inj quad)
export EffectivePCFAndArborealGalois.SquareClassCriterion (adjusted radicand delta delta_transport)

theorem parity_mul (n j : ℕ) (x y : W n) :
    parity n j (x*y) = parity n j x * parity n j y := by
  induction n generalizing j with
  | zero => simp [parity]
  | succ n ih =>
    cases j with
    | zero => rw [parity, parity, parity, map_mul, mul_flip]
    | succ j =>
      simp only [parity, map_mul, mul_part, ih]
      rcases Int.units_eq_one_or (wreath n y).flip with h | h <;>
        simp only [h, one_mul, mul_one, neg_mul_neg] <;> ac_rfl

def prescribe : (n : ℕ) → (ℕ → ℤˣ) → W n
  | 0, _ => 1
  | n+1, f => (wreath n).symm ⟨f 0, fun i =>
      if i = 1 then prescribe n (fun j => f (j+1)) else 1⟩

theorem realizes (n : ℕ) (f : ℕ → ℤˣ) (j : ℕ) (h : j < n) :
    parity n j (prescribe n f) = f j := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [prescribe, parity, MulEquiv.apply_symm_apply]
      simp [parity_one, ih _ j (by omega)]

theorem lost_rank (r : ℕ) (H : Subgroup (W (2*r+3)))
    (h : ∀ w ∈ H, ∀ i < r, parity (2*r+3) (2*i+4) w = parity (2*r+3) 2 w) :
    2^r ≤ H.index := by
  let code (f : Fin r → ℤˣ) := fun j : ℕ =>
    if hj : 4 ≤ j ∧ (j-4)/2 < r then f ⟨(j-4)/2, hj.2⟩ else 1
  let a (f : Fin r → ℤˣ) := prescribe (2*r+3) (code f)
  let q (f : Fin r → ℤˣ) : W (2*r+3) ⧸ H := QuotientGroup.mk (a f)
  have hk (f : Fin r → ℤˣ) (i : Fin r) :
      parity (2*r+3) (2*i.val+4) (a f) = f i := by
    rw [show a f = prescribe _ (code f) from rfl, realizes _ _ _ (by omega)]
    unfold code
    split
    · congr 1
      exact Fin.ext (by simp)
    · omega
  have hz (f : Fin r → ℤˣ) : parity (2*r+3) 2 (a f) = 1 := by
    rw [show a f = prescribe _ (code f) from rfl, realizes _ _ _ (by omega)]
    simp [code]
  have inj : Function.Injective q := by
    intro f g he
    have hm : (a f)⁻¹ * a g ∈ H := QuotientGroup.eq.mp he
    have heq (j : ℕ) : parity (2*r+3) j (a f) * parity (2*r+3) j ((a f)⁻¹ * a g) =
        parity (2*r+3) j (a g) := by
      rw [← parity_mul, mul_inv_cancel_left]
    have hb := heq 2
    rw [hz, hz, one_mul] at hb
    funext i
    have hi := heq (2*i.val+4)
    rwa [hk, hk, h _ hm i.val i.isLt, hb, mul_one] at hi
  have hc := Nat.card_le_card_of_injective q inj
  rwa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ℤˣ),
    Fintype.card_units_int, ← Subgroup.index_eq_card] at hc

theorem same_sign {m k a : ℚ} {n i j : ℕ} (hi : i < n) (hj : j < n)
    (he : adjusted m k a i = adjusted m k a j) (hn : adjusted m k a j ≠ 0)
    (g : Γ) : parity n i (action m k a n g) = parity n j (action m k a n g) := by
  have hv (l : ℕ) (hl : l < n) : g (delta m k l a) =
      scalar (parity n l (action m k a n g)) * delta m k l a := by
    rw [delta_transport m k n l hl, map_ratCast]
    rfl
  have hz : delta m k j a ≠ 0 := by
    intro h
    have hu := radicand m k a j
    rw [h, zero_pow (by decide)] at hu
    exact hn (by exact_mod_cast hu.symm)
  apply scalar_inj
  apply mul_right_cancel₀ hz
  have eq : delta m k i a ^ 2 = delta m k j a ^ 2 := by rw [radicand, radicand, he]
  have h := hv i hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · rw [e, hv j hj] at h; exact h.symm
  · rw [e, map_neg, hv j hj, mul_neg, neg_inj] at h; exact h.symm

theorem cheb_repeats (i : ℕ) : adjusted 0 (-2) 0 (i+1) = 2 := by
  rw [adjusted, sub_zero]
  induction i with
  | zero => norm_num [quad]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    norm_num [quad]

theorem basilica_repeats (i : ℕ) : adjusted 0 (-1) 0 (2*i+2) = -1 := by
  rw [adjusted, sub_zero]
  induction i with
  | zero => norm_num [quad, Function.iterate_succ_apply']
  | succ i ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    norm_num [quad]

theorem zero_portrait (n : ℕ) (g : Γ) : portrait 0 0 n g 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : PreimageAction.root 0 0 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      simp [PreimageAction.root_square]
    apply (wreath n).injective
    rw [portrait, MulEquiv.apply_symm_apply, map_one]
    apply EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext
    · change PreimageAction.changeSign 0 g 0 = 1
      simp [PreimageAction.changeSign, hz]
    · funext i
      change portrait 0 0 n g (PreimageAction.child 0 0 0 i) = 1
      simp [PreimageAction.child, hz, ih]

theorem unbounded_indices (r : ℕ) :
    2^r ≤ (action 0 (-2) 0 (2*r+3)).range.index ∧
    2^r ≤ (action 0 (-1) 0 (2*r+3)).range.index ∧
    2^r ≤ (action 0 0 0 (2*r+3)).range.index := by
  refine ⟨lost_rank _ _ ?_, lost_rank _ _ ?_, lost_rank _ _ ?_⟩
  · rintro _ ⟨g,rfl⟩ i hi
    apply same_sign (by omega) (by omega)
    · rw [cheb_repeats, cheb_repeats]
    · rw [cheb_repeats]; norm_num
  · rintro _ ⟨g,rfl⟩ i hi
    apply same_sign (by omega) (by omega)
    · rw [show 2*i+4 = 2*(i+1)+2 by omega, basilica_repeats]
      exact (basilica_repeats 0).symm
    · rw [show adjusted 0 (-1) 0 2 = -1 from basilica_repeats 0]; norm_num
  · rintro _ ⟨g,rfl⟩ i _
    have he : action 0 0 0 (2*r+3) g = 1 := by
      change portrait 0 0 _ g ((0:ℚ):Ω) = 1
      rw [Rat.cast_zero, zero_portrait]
    rw [he, parity_one, parity_one]

end EffectivePCFAndArborealGalois.SmallImages

#print axioms EffectivePCFAndArborealGalois.SmallImages.parity_mul
#print axioms EffectivePCFAndArborealGalois.SmallImages.realizes
#print axioms EffectivePCFAndArborealGalois.SmallImages.lost_rank
#print axioms EffectivePCFAndArborealGalois.SmallImages.same_sign
#print axioms EffectivePCFAndArborealGalois.SmallImages.cheb_repeats
#print axioms EffectivePCFAndArborealGalois.SmallImages.basilica_repeats
#print axioms EffectivePCFAndArborealGalois.SmallImages.zero_portrait
#print axioms EffectivePCFAndArborealGalois.SmallImages.unbounded_indices
