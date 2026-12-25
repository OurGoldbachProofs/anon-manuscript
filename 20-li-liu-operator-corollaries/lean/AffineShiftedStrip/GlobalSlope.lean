import AffineShiftedStrip.SlopeObstruction
import AffineShiftedStrip.LocalAdmissibility

namespace AffineShiftedStrip.Places
open Singular Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [Fintype K] (s : Finset (Place K))
    {h c : K[X]}

def polyAt (i : s) := i.val.val

theorem localData (hq : Fintype.card K = 2) (hp : IsCoprime c h) :
    Singular.Places (polyAt s) (divOn s h) (divOn s c) :=
  ⟨hq, Subtype.val_injective.comp Subtype.val_injective, fun i => i.1.2.1, fun i => i.1.2.2,
   fun i hi hc => i.1.2.2.not_isUnit (hp.isRelPrime hi hc)⟩

theorem binaryNorm (hq : Fintype.card K = 2) : normOn s = binarySize (polyAt s) := by
  funext i
  change (Fintype.card K:ℝ)^deg i.val = (2:ℝ)^deg i.val
  rw [hq]
  norm_num

omit [Fintype K] in
theorem slopeBudget (hc : c ≠ 0) :
    ∑ i ∈ slopeSet (divOn s c), orderAt (polyAt s) i ≤ c.natDegree := by
  let t := slopeSet (divOn s c)
  have cp := coprime_family (s := t) (P := polyAt s)
    (Subtype.val_injective.comp Subtype.val_injective).injOn
    (fun i _ => i.1.2.1) (fun i _ => i.1.2.2)
  have hd := natDegree_le_of_dvd (prod_dvd_of_coprime cp
    (show ∀ i ∈ t, polyAt s i ∣ c from fun _ hi => (mem_filter.mp hi).2)) hc
  rw [natDegree_prod _ _ (fun i _ => i.1.2.1.ne_zero)] at hd
  exact hd

theorem scale (hq : Fintype.card K = 2) :
    tail norm s * normFactor (polyAt s) (divOn s h) =
      constantInf (norm (K := K)) * normPhi (normOn s) (divOn s h) := by
  have hpos := constant_pos (normOn s) (fun i => norm_ge i.1)
  rw [normFactor, ← binaryNorm s hq]
  change constantInf (norm (K := K)) / primeConstant (normOn s) * _ = _
  rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']

theorem liftRead (hq : Fintype.card K = 2) (hh : h ≠ 0) (hc : c ≠ 0)
    {r : ℤ} (hs : Covers s h c r.toNat) :
    read (F h c) r = tail norm s * read (binaryF (polyAt s) (divOn s h) (divOn s c)) r := by
  unfold Singular.read
  split
  · rw [table_coeff s hh hc hs,hq,binaryNorm s hq]
    norm_num [binaryF]
    exact Or.inl rfl
  rw [mul_zero]

theorem liftDiagonal (hq : Fintype.card K = 2) (hh : h ≠ 0) (hc : c ≠ 0)
    (g : ℕ) (r : ℤ) (hs : Covers s h c (r+g).toNat) :
    diagonal (F h 1) (F h c) g r =
      tail norm s * diagonal (binaryF (polyAt s) (divOn s h) (fun _ => False))
        (binaryF (polyAt s) (divOn s h) (divOn s c)) g r := by
  have he : divOn s (1:K[X]) = (fun _ => False) :=
    funext fun i => propext (iff_false_intro
      (fun hd => i.1.2.2.not_isUnit (isUnit_iff_dvd_one.mpr hd)))
  have hs' : Covers s h 1 r.toNat := by
    intro i hi
    apply hs
    rw [natDegree_one] at hi
    omega
  rw [Singular.residual,Singular.residual,forward,forward,liftRead s hq hh hc hs,liftRead s hq hh one_ne_zero hs',he]
  ring

theorem universalLarge (hq : Fintype.card K = 2) (hh : h ≠ 0) (hc : c ≠ 0)
    (hp : IsCoprime c h) (hg : 30 ≤ c.natDegree) (hs : Covers s h c c.natDegree) :
    diagonal (F h 1) (F h c) c.natDegree (-1) ≤
      -(constantInf (norm (K := K)) * normPhi (normOn s) (divOn s h))/16 := by
  have H := localData s hq hp
  have ht : (Singular.forced (polyAt s) (divOn s h) (divOn s c)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_count s)
    intro i hi
    rw [binaryNorm s hq]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have hbig := largeSlope H _ hg (slopeBudget s hc) ht
  rw [liftDiagonal s hq hh hc _ _ (cover_mono s hs (by omega)),Singular.residual,lowZero H _ (by omega),
    zero_sub, ← scale s hq]
  linarith only [mul_le_mul_of_nonneg_left hbig (tail_bounds s).1.le]

theorem universalShort (hq : Fintype.card K = 2) (hh : h ≠ 0) (hc : c ≠ 0)
    (hp : IsCoprime c h) (hg : 1 ≤ c.natDegree) (hs : Covers s h c 2) :
    let r : ℤ := (Singular.forced (polyAt s) (divOn s h) (divOn s c)).card - (c.natDegree:ℤ)
    diagonal (F h 1) (F h c) c.natDegree r ≤
      -(constantInf (norm (K := K)) * normPhi (normOn s) (divOn s h))/2^c.natDegree := by
  have H := localData s hq hp
  have ht : (Singular.forced (polyAt s) (divOn s h) (divOn s c)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_count s)
    intro i hi
    rw [binaryNorm s hq]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  dsimp only
  rw [liftDiagonal s hq hh hc _ _ (cover_mono s hs (by omega)), ← scale s hq]
  exact (mul_le_mul_of_nonneg_left (boundedSlope H _ hg) (tail_bounds s).1.le).trans_eq (by ring)

end
end AffineShiftedStrip.Places
