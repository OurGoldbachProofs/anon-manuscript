import AlgebraicLifting.HStarV7.Shift
import AlgebraicLifting.HStar.Boundary

/-! Lattice centres in integral dilations and the exact translation of the counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise


variable {ι : Type} [Fintype ι] {P Q : Set (ι → ℝ)} {s c : ℕ}

/-- Translate a dilation by an integral vector. -/
def centered (P : Set (ι → ℝ)) (c : ℕ) (o : ι → ℤ) :=
  (fun x => x - embedZ o) '' ((c : ℝ) • P)

omit [Fintype ι] in
theorem centered_hull (hp : IntegralHull P) (c : ℕ) (o : ι → ℤ) :
    IntegralHull (centered P c o) := by
  have hh := scale_hull hp c
  obtain ⟨V,hv,h⟩ := hh
  refine ⟨(fun z => z-o) '' V,hv.image _,?_⟩
  rw [centered,h,Set.image_image,show (fun z => embedZ (z-o)) =
    fun z => embedZ z + -embedZ o by ext; simp [embedGrid,sub_eq_add_neg],
    ← Set.image_image (g := fun x => x + -embedZ o) (f := embedZ),← Set.add_singleton,convexHull_add,convexHull_singleton,Set.add_singleton]
  simp only [sub_eq_add_neg]

omit [Fintype ι] in
theorem centered_interior (P : Set (ι → ℝ)) (hc : 0 < c) (o : ι → ℤ) :
    interior (centered P c o) = centered (interior P) c o := by
  have h := (Homeomorph.subRight (embedZ o)).image_interior ((c : ℝ) • P)
  rw [interior_smul₀ (Nat.cast_ne_zero.mpr hc.ne')] at h
  exact h.symm

omit [Fintype ι] in
theorem centered_zero (hc : 0 < c) (o : ι → ℤ) :
    (0 : ι → ℝ) ∈ interior (centered P c o) ↔ embedZ o ∈ (c : ℝ) • interior P := by
  rw [centered_interior _ hc,centered,Set.image_sub_right,Set.mem_preimage,zero_add]

theorem centered_count (P : Set (ι → ℝ)) (hn : P.Nonempty) (o : ι → ℤ) (t : ℕ) :
    count (centered P c o) t = count P (t*c) := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · rw [zero_mul,centered,count_zero (hn.smul_set.image _),count_zero hn]
  have h₀ : -embedZ o ∈ standardGrid ι := (standardGrid ι).neg_mem
    ((mem_standardGrid _).mpr ⟨_,rfl⟩)
  have e := embed_count (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) Function.injective_id
    (fun _ => Iff.rfl) h₀ ((c : ℝ) • P) ht
  simp only [LinearMap.id_apply,← sub_eq_add_neg] at e
  rw [centered,e,count,count,smul_smul,Nat.cast_mul]

theorem centered_shift (hi : (interior P).Nonempty) (hc : 0 < c) (o : ι → ℤ) :
    (∀ t : ℕ, count (interior (centered P c o)) (t+1) = count (centered P c o) t) ↔
    (∀ t : ℕ, count (interior P) (t*c+c) = count P (t*c)) := by
  simp only [centered_interior _ hc,centered_count _ hi,centered_count _ (hi.mono interior_subset),
    Nat.succ_mul]

omit [Fintype ι] in
theorem interior_plus (hp : Convex ℝ P) {r t : ℕ} (hr : 0 < r) :
    (t : ℝ) • P + (r : ℝ) • interior P ⊆ (↑(t+r : ℕ) : ℝ) • interior P := by
  rw [← interior_smul₀ (Nat.cast_ne_zero.mpr hr.ne'),← interior_smul₀
    (Nat.cast_ne_zero.mpr (by omega : t+r ≠ 0)),Nat.cast_add,
    hp.add_smul (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact interior_maximal (Set.add_subset_add_left interior_subset) isOpen_interior.add_left

theorem interior_grows (hp : IntegralHull P) {r t : ℕ}
    (hr : 0 < r) {o : ι → ℤ} (ho : embedZ o ∈ (r : ℝ) • interior P) :
    count P t ≤ count (interior P) (t+r) := by
  have hc : IsCompact P := by obtain ⟨_,hv,rfl⟩ := hp; exact (hv.image _).isCompact_convexHull _
  have hv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  let T := {z : ι → ℤ // embedZ z ∈ (↑(t+r : ℕ) : ℝ) • interior P}
  have ht : Finite T := Set.finite_coe_iff.mpr ((grid_finite (hc.smul (↑(t+r : ℕ) : ℝ))).subset
    (Set.preimage_mono (Set.smul_set_mono interior_subset)))
  let f (z : {z : ι → ℤ // embedZ z ∈ (t : ℝ) • P}) : T := ⟨z.val + o,by
    rw [show embedZ (z.val + o) = embedZ z.val + embedZ o by ext; simp [embedGrid]]
    exact interior_plus hv hr (Set.add_mem_add z.property ho)⟩
  exact Nat.card_le_card_of_injective f fun _ _ h =>
    Subtype.ext (add_right_cancel (congrArg (fun z : T => z.val) h))

theorem earlier_empty [Nonempty ι] (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (h : count (interior P) c = 1) (r : ℕ) (hr : 0 < r) (hlt : r < c) :
    count (interior P) r = 0 := by
  by_contra hn
  obtain ⟨⟨z,hz⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1
  have hu := interior_grows (t := c-r) hp hr hz
  rw [Nat.sub_add_cancel hlt.le,h] at hu
  have hl := grid_boundary_card (scale_hull hp (c-r)) (hi.mono interior_subset).smul_set
  have hv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  have hcount : count ((↑(c-r : ℕ) : ℝ) • P) 1 = count P (c-r) := by
    rw [count,count,Nat.cast_one,one_smul]
  rw [hcount,scale_dim _ (Nat.cast_ne_zero.mpr (by omega)),full_dim hv hi] at hl
  have hpos := Fintype.card_pos (α := ι)
  omega

theorem unit_interior (hp : IntegralHull Q) (ho : 0 ∈ interior Q)
    (hs : ∀ t : ℕ, count (interior Q) (t+1) = count Q t)
    (t : ℕ) {z : ι → ℤ} (hz : embedZ z ∈ (↑(t+1 : ℕ) : ℝ) • interior Q) :
    embedZ z ∈ (t : ℝ) • Q := by
  let A := embedZ ⁻¹' ((t : ℝ) • Q)
  let B := embedZ ⁻¹' ((↑(t+1 : ℕ) : ℝ) • interior Q)
  have hc : IsCompact Q := by obtain ⟨_,hv,rfl⟩ := hp; exact (hv.image _).isCompact_convexHull _
  have hv : Convex ℝ Q := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  have hf : B.Finite := (grid_finite (hc.smul (↑(t+1 : ℕ) : ℝ))).subset
    (Set.preimage_mono (Set.smul_set_mono interior_subset))
  have hu : A ⊆ B := by
    intro x hx
    have ho' : (0 : ι → ℝ) ∈ ((↑(1 : ℕ) : ℝ) • interior Q) := by simpa using ho
    have hm : embedZ x + 0 ∈ (↑(t+1 : ℕ) : ℝ) • interior Q :=
      interior_plus hv Nat.one_pos (Set.add_mem_add hx ho')
    rwa [add_zero] at hm
  have he : B.ncard ≤ A.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact (hs t).le
  exact (Set.eq_of_subset_of_ncard_le hu he hf).ge (show z ∈ B from hz)

end AlgebraicLifting.HStarV7
