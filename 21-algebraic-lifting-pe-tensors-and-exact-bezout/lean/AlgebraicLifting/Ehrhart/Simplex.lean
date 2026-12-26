import AlgebraicLifting.Ehrhart.Polynomiality

/-! Direct lattice-simplex formulas in the homogenized basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial MeasureTheory
variable {β ι : Type} [Fintype β] [Fintype ι]
namespace Frame

variable (F : Frame β ι)

def simplex : Set (ι → ℝ) := convexHull ℝ (Set.range (embedZ ∘ F.vertices))

omit [Fintype ι] in
theorem compact : IsCompact F.simplex :=
  (Set.finite_range _).isCompact_convexHull ℝ

omit [Fintype ι] in
theorem simplex_convex : Convex ℝ F.simplex := convex_convexHull _ _

include F in
theorem vertices_exist : Nonempty β := by
  have h := F.size
  exact Fintype.card_pos_iff.mp (h.symm ▸ Nat.succ_pos _)

theorem cone_eq :
    cone (liftMap (embedZ ∘ F.vertices)) =
      F.coord.toContinuousLinearEquiv.toHomeomorph ⁻¹' (Set.Ici 0) := by
  ext x
  change (∃ z, 0 ≤ z ∧ liftMap (embedZ ∘ F.vertices) z = x) ↔ 0 ≤ F.coord x
  simp_rw [← F.inverse,LinearEquiv.symm_apply_eq]
  simp

theorem simplex_dilate {t : ℝ} (ht : 0 ≤ t) (x : ι → ℝ) :
    x ∈ t • F.simplex ↔ 0 ≤ F.coord (t,x) := by
  let _ := F.vertices_exist
  rw [simplex,← cone_slice _ ht (Set.range_nonempty _),F.cone_eq]
  rfl

theorem simplex_mem (x : ι → ℝ) : x ∈ F.simplex ↔ 0 ≤ F.coord (1,x) := by
  simpa only [one_smul] using F.simplex_dilate (t := 1) zero_le_one x

theorem simplex_dilate_interior {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    x ∈ t • interior F.simplex ↔ ∀ i, 0 < F.coord (t,x) i := by
  rw [simplex,← cone_open_slice _ ht,F.cone_eq,← Homeomorph.preimage_interior,← Set.pi_univ_Ici,
    interior_pi_set (Set.finite_univ)]
  simp only [interior_Ici,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ioi]
  rfl

theorem simplex_full : (interior F.simplex).Nonempty := by
  let u : β → ℝ := fun _ => 1
  let x := F.coord.symm u
  have hx : F.coord x = u := F.coord.apply_symm_apply _
  have h : 0 < x.1 := by
    rw [← F.height,hx]
    let _ := F.vertices_exist
    exact sum_pos (fun i _ => one_pos) univ_nonempty
  have hy := (F.simplex_dilate_interior h x.2).mpr (by rw [Prod.mk.eta,hx]; exact fun _ => one_pos)
  obtain ⟨y,hy',_⟩ := Set.mem_smul_set.mp hy
  exact ⟨y,hy'⟩

omit [Fintype ι] in
theorem slice_count (v : β → ℝ) (S : Set (ι → ℝ)) (t : ℕ)
    (h : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • S ↔
      ∀ i, side (v i) (F.coord ((t : ℝ),embedZ z) i)) :
    Nat.card (F.Slice v t) = count S t := by
  have he (z : Grid ι) (hz : z.1 = t) : castGrid z = ((t : ℝ),embedZ z.2) :=
    Prod.ext (by change (z.1 : ℝ) = _; rw [hz,Int.cast_natCast]) rfl
  let f : F.Slice v t → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S} := fun z =>
    ⟨z.val.2,(h _).mpr (by rw [← he z.val z.property.1]; exact z.property.2)⟩
  exact Nat.card_eq_of_bijective f ⟨fun a b hab => Subtype.ext
    (Prod.ext (a.property.1.trans b.property.1.symm) (congrArg Subtype.val hab)),fun z =>
    ⟨⟨(t,z.val),rfl,by rw [he _ rfl]; exact (h _).mp z.property⟩,rfl⟩⟩

theorem closed_count (t : ℕ) :
    Nat.card (F.Slice (fun _ => 1) t) = count F.simplex t := by
  apply F.slice_count
  intro z
  rw [F.simplex_dilate (Nat.cast_nonneg t)]
  exact ⟨fun h i => ⟨h i,fun _ => one_pos⟩,fun h i => (h i).1⟩

theorem interior_count {t : ℕ} (ht : 0 < t) :
    Nat.card (F.Slice (-(fun _ => 1 : β → ℝ)) t) = count (interior F.simplex) t := by
  apply F.slice_count
  intro z
  rw [F.simplex_dilate_interior (Nat.cast_pos.mpr ht)]
  refine forall_congr' fun i => ?_
  simp only [Pi.neg_apply,side,not_lt_of_ge (neg_nonpos.mpr zero_le_one),imp_false]
  exact ⟨fun h => ⟨h.le,h.ne'⟩,fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩

theorem simplex_ehrhart : IsEhrhart F.simplex (F.poly (fun _ => 1)) := by
  let _ := F.vertices_exist
  have he (t : ℕ) : (F.poly (fun _ => 1)).eval (t : ℝ) = count F.simplex t := by
    rw [F.eval_closed (fun _ => one_ne_zero) ⟨Classical.arbitrary β,one_pos⟩,F.closed_count]
  obtain ⟨hd,hl,h₀⟩ := top_coefficient F.compact F.simplex_convex F.simplex_full
    (F.poly_degree _) he
  refine ⟨hd,hl,h₀,he,fun t ht => ?_⟩
  rw [F.eval_negative (fun _ => one_ne_zero) ht,F.interior_count ht]

end Frame

end AlgebraicLifting.Ehrhart
