import CondensedAnalytic.OperatorIdeals.C3Lines
import CondensedAnalytic.OperatorIdeals.C3Classes
import CondensedAnalytic.OperatorIdeals.C3GeoZeros

/-! Seven-dimensional tangent complements for a nine-dimensional quadric. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}

lemma line_bounds [Fintype E] [DecidableEq E] (h : Lines B R) (hp : 3 ≤ p)
    (hb : (univ.filter fun x => B x x = 0).card = p^8) :
    p^7 ≤ Fintype.card ↥R ∧ Fintype.card ↥R ≤ 2*p^7 := by
  have he := h.card
  rw [card_cone,hb] at he
  have hp' : 1 ≤ p := by omega
  have hp5 : 1 ≤ p^7 := one_le_pow₀ hp'
  rw [Fintype.card_coe]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    rw [he,Nat.mul_sub,mul_one,← pow_succ]
    exact Nat.sub_le_sub_left hp5 _
  · apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    rw [he,mul_comm 2,mul_assoc]
    exact (Nat.sub_le _ _).trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega))

structure Slice (B : LinearMap.BilinForm (ZMod p) E) (x : E) where
  T : Submodule (ZMod p) E
  rank : finrank (ZMod p) T = 7
  nondeg : (B.restrict T).Nondegenerate
  reduce : ∀ y : E, B y x = 0 → ∃! u : T, ∃ c : ZMod p, y = u.val + c • x
  ortho : ∀ u : T, B u.val x = 0

def slices [Fintype E] (h : Lines B R) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (x : ↥R) : Slice B x.val :=
  Classical.choice (by
    obtain ⟨T,ht,hb',hu,he⟩ :=
      split_isotropic hs hb (h.valid _ x.property).1 (h.valid _ x.property).2
    exact ⟨⟨T,by omega,hb',hu,he⟩⟩)

theorem Slice.clear {x : E} (s : Slice B x) (v : s.T) {c : ZMod p}
    (hv : v.val = c • x) : v = 0 := by
  have h := s.reduce v.val (s.ortho v)
  exact h.unique ⟨0,by simp⟩ ⟨c,by simpa using hv⟩

theorem Slice.no_multiple {x : E} (s : Slice B x) (hx : x ≠ 0)
    (v : s.T) (hv : v ≠ 0) (a b : ZMod p)
    (h : a • x + b • v.val = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    apply hv
    apply s.clear v (c := b⁻¹ * (-a))
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hn]
  rw [hb,zero_smul,add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right hx,hb⟩

lemma Slice.cone_card [Fintype E] [DecidableEq E] {x : E}
    (hp : 3 ≤ p) (hs : B.IsSymm) (s : Slice B x) :
    Fintype.card ↥(cone (B.restrict s.T)) = p^6-1 := by
  rw [Fintype.card_coe,card_cone,odd_zeros (m := 3) hp (hs.restrict _) s.nondeg s.rank]

lemma Slice.bucket_card [Fintype E] {x : E} (s : Slice B x) : Fintype.card s.T = p^7 := by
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

lemma flag_card {f : ↥R → ι → Fin (p^7)} {A : ι → E →ₗ[ZMod p] E}
    (h : ∀ x : ↥R, ∀ i j, f x i = f x j ↔
      ∃ c : ZMod p, A i x.val - A j x.val = c • x.val) (i j : ι) :
    (univ.filter fun x => f x i = f x j).card =
      (R.filter fun x => ∃ c : ZMod p, A i x - A j x = c • x).card := by
  simp_rw [card_filter,h]
  exact sum_coe_sort R (fun x => if ∃ c : ZMod p, A i x - A j x = c • x then 1 else 0)

def M0 [Fintype E] (s : ∀ x : ↥R, Slice B x.val)
    (A : ι → E →ₗ[ZMod p] E) (i j : ι) : ℝ :=
  (R.card:ℝ)⁻¹ * ∑ x : ↥R, ((C3.cone (B.restrict (s x).T)).card:ℝ)⁻¹ *
    ∑ y ∈ C3.cone (B.restrict (s x).T),
      C3.mark p (B (A i x.val) y.val) (B (A j x.val) y.val)

end CondensedAnalytic.OperatorIdeals.Further
