import AlgebraicLifting.PolytopeEuler.Labels

/-! Every original boundary face survives on the roof. At a maximizer of
the sum of its rows, a missing row gives a feasible increasing direction
from the two supporting affine functions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar
namespace Star

variable {d : ℕ}
variable {s a t : Finset (Fin d → ℝ)} {o : (Fin d → ℝ)}


variable {B : TopFan s o} {x : V d}

structure Support (B : TopFan s o) (T : Finset (Row s)) (z : V d) : Prop where
  neg : z 0 < 0
  zero : ∀ i ∈ T, B.D.L i z = 0
  strict : ∀ i, i ≠ none → i ∉ T → B.D.L i z < 0

theorem Support.nonpos {T : Finset (Row s)} {z : V d} (h : Support B T z) (i) (hi : i ≠ none) :
    B.D.L i z ≤ 0 := by
  by_cases he : i ∈ T
  · exact (h.zero i he).le
  exact (h.strict i hi he).le

theorem support_out {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : Finset F} {u : Dual ℝ F} {r : ℝ}
    (h : ∀ y ∈ X \ Y, u y < r) (i : ↥X) (hi : i.val ∉ Y) : u i.val < r :=
  h _ (mem_sdiff.mpr ⟨i.property,hi⟩)

theorem Context.support (h : Context s o) (B : TopFan s o) (ha : a ∈ boundary s) :
    ∃ z, Support B (labels s o a) z := by
  obtain ⟨u,r,hu,he,hl⟩ := support_strict ha h.hi
  obtain ⟨z,hz⟩ := Cap.affine_functional o (LinearMap.toContinuousLinearMap u) (-r)
  have h₀ : z 0 < 0 := by
    rw [← Cap.normal_self o z,hz]
    exact sub_neg.mpr hu
  have H (i : Index s) : B.D.L (some i) z = u (point s o i) - r := by
    rw [B.row_some]
    exact hz _
  refine ⟨z,h₀,?_,?_⟩
  · rintro (_|i) hi
    · exact ((h.proper (boundary_sub ha) hi).1 rfl).elim
    rw [H]
    exact sub_eq_zero.mpr (he _ (mem_labels.mp hi))
  rintro (_|(_|i)) hi hn
  · exact (hi rfl).elim
  · rw [H]
    exact sub_neg.mpr hu
  rw [H]
  exact sub_neg.mpr (support_out hl i (fun e => hn (mem_labels.mpr e)))

theorem Context.direction (h : Context s o) (ha : a ∈ boundary s) (hx : x ∈ B.D.K B.h) :
    ∃ z, (∀ i ∈ active B.D.L B.h x, B.D.L i z ≤ 0) ∧
      (∀ i ∈ labels s o a, 0 ≤ B.D.L i z) ∧
      ∀ i ∈ labels s o a, i ∉ outer B x → 0 < B.D.L i z := by
  obtain ⟨w,hw⟩ := h.support B (h.boundary_outer hx)
  rw [h.labels_decode (Subset.refl (outer B x))] at hw
  obtain ⟨v,hv⟩ := h.support B ha
  have he : B.D.L (some none) = LinearMap.proj 0 := by
    ext y
    rw [B.row_some]
    exact Cap.normal_self _ _
  by_cases hb : none ∈ active B.D.L B.h x
  · refine ⟨-w,?_,?_,?_⟩
    · intro i hi
      rw [map_neg]
      rcases i with _|(_|j)
      · rw [B.row_none,neg_neg]
        exact hw.neg.le
      · exact (B.separate none B.centre_mem ⟨x,hx,hi,hb⟩).elim
      rw [hw.zero _ (mem_outer.mpr ⟨by simp,by simp,hi⟩),neg_zero]
    · intro i hi
      rw [map_neg]
      exact neg_nonneg.mpr (hw.nonpos _ (h.proper (boundary_sub ha) hi).1)
    intro i hi hn
    rw [map_neg]
    exact neg_pos.mpr (hw.strict _ (h.proper (boundary_sub ha) hi).1 hn)
  let c := w 0 / v 0
  have hc : 0 < c := div_pos_of_neg_of_neg hw.neg hv.neg
  refine ⟨c • v - w,?_,?_,?_⟩
  · intro i hi
    rcases i with _|(_|j)
    · exact (hb hi).elim
    · rw [he,map_sub,map_smul,LinearMap.proj_apply,LinearMap.proj_apply,smul_eq_mul]
      rw [show c * v 0 = w 0 from div_mul_cancel₀ _ hv.neg.ne,sub_self]
    rw [map_sub,map_smul,smul_eq_mul,hw.zero _ (mem_outer.mpr ⟨by simp,by simp,hi⟩),sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hv.nonpos _ (by simp))
  · intro i hi
    rw [map_sub,map_smul,hv.zero i hi,smul_zero,zero_sub]
    exact neg_nonneg.mpr (hw.nonpos _ (h.proper (boundary_sub ha) hi).1)
  intro i hi hn
  rw [map_sub,map_smul,hv.zero i hi,smul_zero,zero_sub]
  exact neg_pos.mpr (hw.strict _ (h.proper (boundary_sub ha) hi).1 hn)

theorem Context.tight (h : Context s o) (B : TopFan s o) (ha : a ∈ boundary s) :
    ∃ x ∈ B.D.K B.h, ∀ i ∈ labels s o a, i ∈ active B.D.L B.h x := by
  let p := ∑ i ∈ labels s o a, B.D.L i
  obtain ⟨x,hx,hm⟩ := extreme_max (B.D.body B.mem).compact (B.D.body B.mem).ne p
  refine ⟨x,hx.1,?_⟩
  intro i hi
  by_contra hn
  obtain ⟨z,hz,h₁,h₂⟩ := h.direction ha hx.1
  have hp : 0 < p z := by
    unfold p
    rw [LinearMap.sum_apply]
    exact sum_pos' h₁ ⟨i,hi,h₂ _ hi (fun he => hn (mem_outer.mp he).2.2)⟩
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (feasible_direction hx.1 z hz)).exists
  have he := hm _ ht'
  rw [map_add,map_smul,smul_eq_mul] at he
  exact (mul_pos ht hp).not_ge ((add_le_iff_nonpos_right _).mp he)

def patches (B : TopFan s o) : Finset (Finset (Row s)) :=
  B.roof.biUnion fun x => (outer B x).powerset

theorem mem_patches {T : Finset (Row s)} : T ∈ patches B ↔ ∃ x ∈ B.roof, T ⊆ outer B x := by
  simp [patches]

theorem Context.labels_mem (h : Context s o) (B : TopFan s o) (ha : a ∈ boundary s) :
    labels s o a ∈ patches B := by
  obtain ⟨q,_,_,_,hd⟩ := B.generic_tilt B.centre_mem
  have hn : none ∉ labels s o a := fun hi => (h.proper (boundary_sub ha) hi).1 rfl
  obtain ⟨x,hx,hx',_⟩ := Cap.maximize (B := B) (q := tilt o q) hd _ hn (h.tight B ha)
  exact mem_patches.mpr ⟨x,hx,fun i hi =>
    mem_outer.mpr ⟨(h.proper (boundary_sub ha) hi).1,(h.proper (boundary_sub ha) hi).2,hx' i hi⟩⟩

theorem Context.patch_sum {R : Type} [AddCommMonoid R] (h : Context s o)
    (B : TopFan s o) (g : ℕ → R) :
    ∑ a ∈ boundary s, g a.card = ∑ T ∈ patches B, g T.card := by
  refine sum_bij (fun a _ => labels s o a) (fun a ha => h.labels_mem B ha) ?_ ?_ ?_
  · intro a ha b hb e
    rw [← decode_labels o (boundary_sub ha),← decode_labels o (boundary_sub hb),e]
  · intro T hT
    obtain ⟨x,hx,hsub⟩ := mem_patches.mp hT
    have hd := h.boundary_outer ((B.mem_roof x).mp hx).1.1
    exact ⟨decode o T,h.simp.down hd (image_mono (Projected s o) hsub),h.labels_decode hsub⟩
  intro a ha
  rw [h.label_size (boundary_sub ha)]

end Star
end AlgebraicLifting.PolytopeEuler

