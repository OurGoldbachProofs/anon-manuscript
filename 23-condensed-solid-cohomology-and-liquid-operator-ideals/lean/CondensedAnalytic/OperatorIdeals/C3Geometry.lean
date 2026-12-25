import CondensedAnalytic.OperatorIdeals.C3Partitions
import CondensedAnalytic.OperatorIdeals.C3Flags
import CondensedAnalytic.OperatorIdeals.C3GeoError

/-! From skew maps with a bounded number of collisions to an identity presentation. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3
variable {p L : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}

lemma Slice.cone_card [Fintype E] [DecidableEq E] {x : E}
    (hp : 3 ≤ p) (hs : B.IsSymm) (s : Slice B x) :
    Fintype.card ↥(cone (B.restrict s.T)) = p^4-1 := by
  rw [Fintype.card_coe,card_cone,odd_zeros (m := 2) hp (hs.restrict _) s.nondeg s.rank]

lemma Slice.bucket_card [Fintype E] {x : E} (s : Slice B x) : Fintype.card s.T = p^5 := by
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,s.rank]

lemma Slice.collision {x : E} (s : Slice B x) {u v : s.T} {a b : E} {c d : ZMod p}
    (ha : a = u.val + c • x) (hb : b = v.val + d • x) :
    u = v ↔ ∃ t : ZMod p, a-b = t • x := by
  rw [ha,hb,add_sub_add_comm,← sub_smul]
  constructor
  · rintro rfl
    exact ⟨c-d,by simp⟩
  rintro ⟨t,ht⟩
  apply sub_eq_zero.mp
  apply s.clear (u-v) (c := t - (c-d))
  rw [sub_smul,← ht,add_sub_cancel_right]
  rfl

lemma Slice.read {x : E} (s : Slice B x) (hs : B.IsSymm) {u : s.T} {a : E} {c : ZMod p}
    (ha : a = u.val + c • x) (v : s.T) :
    B a v.val = B.restrict s.T u v := by
  change B a v.val = B u.val v.val
  rw [ha]
  simp [hs.eq x v.val,s.ortho v]

variable {ι : Type} [DecidableEq E]

lemma flag_card {f : ↥R → ι → Fin (p^5)} {A : ι → E →ₗ[ZMod p] E}
    (h : ∀ x : ↥R, ∀ i j, f x i = f x j ↔
      ∃ c : ZMod p, A i x.val - A j x.val = c • x.val) (i j : ι) :
    (univ.filter fun x => f x i = f x j).card =
      (R.filter fun x => ∃ c : ZMod p, A i x - A j x = c • x).card := by
  simp_rw [card_filter,h]
  exact sum_coe_sort R (fun x => if ∃ c : ZMod p, A i x - A j x = c • x then 1 else 0)

theorem from_geometry [Fintype ι] [DecidableEq ι] [Fintype E] (hp : 3 ≤ p) (hn : Fintype.card ι = p^13) (hl : p^26 * 3^64 < 2^L)
    (hs : B.IsSymm) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 7)
    (l : Lines B R) (A : ι → E →ₗ[ZMod p] E)
    (hA : ∀ i u v, B (A i u) v = -B (A i v) u)
    (S : ℕ → ι → Finset ι)
    (hS : ∀ j, 1 ≤ j → j ≤ 3 → ∀ h, (S j h).card ≤ 64*p^(13-3*j))
    (he : ∀ i h, i ≠ h → ∀ j, j ≤ 3 → (j = 3 ∨ i ∉ S (j+1) h) →
      (R.filter fun x => ∃ c : ZMod p, A i x - A h x = c • x).card ≤ 21*p^j) :
    HalfCost (eye (ι := ι)) ((576+756*(L:ℝ))*(p:ℝ)^21) := by
  have ha (i x) : B (A i x) x = 0 := by
    have ht : (2:ZMod p) ≠ 0 := by
      have hh := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
      simpa using hh
    exact (mul_eq_zero.mp (show 2*B (A i x) x = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (hA i x x))).resolve_left ht
  obtain ⟨hk,hk'⟩ := l.bounds hp (odd_zeros (m := 3) hp hs hb hd)
  have hn' : 1 < p^4 := one_lt_pow₀ (by omega) (by decide)
  let _ : Nonempty ↥R := Fintype.card_pos_iff.mp ((pow_pos (by omega : 0 < p) _).trans_le hk)
  let _ : Nonempty (Fin (p^4-1)) := ⟨⟨0,by omega⟩⟩
  let s := l.slices hs hb hd
  let v (x : ↥R) := (Fintype.equivFinOfCardEq ((s x).cone_card hp hs)).symm
  let e (x : ↥R) := Fintype.equivFinOfCardEq (s x).bucket_card
  choose w c hw using fun (x : ↥R) (i : ι) => ((s x).reduce (A i x.val) (ha _ _)).exists
  let f (x : ↥R) (i : ι) := e x (w x i)
  let u (x : ↥R) (z : Fin (p^5)) (j : ι) : ℝ :=
    (if (e x).symm z = w x j then 1 else (0:ℝ)) - (Fintype.card (Fin (p^4-1)):ℝ)⁻¹ *
      ∑ t, mark p (B.restrict (s x).T ((e x).symm z) (v x t).val)
        (B.restrict (s x).T (w x j) (v x t).val)
  have hu (x z i) : |u x z i| ≤ 2/(p:ℝ)^2 :=
    local_error hp (hs.restrict _) (s x).nondeg (s x).rank (v x) _ _
  have hf (x : ↥R) (i j : ι) : f x i = f x j ↔
      ∃ t : ZMod p, A i x.val - A j x.val = t • x.val :=
    (e x).injective.eq_iff.trans ((s x).collision (hw x i) (hw x j))
  refine partition_criterion hp hn hl hk hk' (by rw [Fintype.card_fin]; omega)
    (ZMod.card p) f (look A s v) u hu ?_ (duplicates l hs A ha s v) S hS ?_
  · intro x i j
    have hj (i : ι) (t : Fin (p^4-1)) :
        look A s v (x,t) i = B.restrict (s x).T (w x i) (v x t).val :=
      (s x).read hs (hw x i) _
    simp only [test,hj,u,f,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
    ring
  intro i j hij t ht ht'
  rw [flag_card hf i j]
  exact he i j hij t ht ht'

end CondensedAnalytic.OperatorIdeals.C3
