import AlgebraicLifting.HStarV7.Growth
import AlgebraicLifting.HStar.Boundary

/-! Start with a triangulation having a single interior vertex and all
boundary lattice points. Each closed tile meets other tiles in faces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open HStar.Cap LogConcave.Fan

variable {d : ℕ} {α : Type} {w : α → Fin d → ℤ} {o : α}

abbrev poly (w : α → Fin d → ℤ) := convexHull ℝ (Set.range (embedZ ∘ w))

def marked (w : α → Fin d → ℤ) (u : Fin d → ℤ) := embedZ u ∈ interior (poly w)

theorem central_points [Nonempty (Fin d)] {P : Set (Fin d → ℝ)}
    (hp : IntegralHull P) (hi : 0 < count (interior P) 1) :
    ∃ (α : Type) (_ : Fintype α) (w : α → Fin d → ℤ) (o : α) (U : Finset (Fin d → ℤ)),
      Function.Injective (embedZ ∘ w) ∧ P = poly w ∧ (∀ i, marked w (w i) ↔ i = o) ∧
      (∀ u ∈ U, marked w u ∧ ∀ i, w i ≠ u) ∧ U.card + 1 = count (interior P) 1 ∧
      Fintype.card α + U.card = count P 1 := by
  classical
  rw [count_one] at hi
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hi).1
  have hc : IsCompact P := by
    obtain ⟨_,hV,rfl⟩ := hp
    exact (hV.image _).isCompact_convexHull ℝ
  let A := embedZ ⁻¹' P
  let I := embedZ ⁻¹' (interior P)
  let U := I \ {x}
  let B := A \ U
  have ha : A.Finite := grid_finite hc
  have hi' : I.Finite := ha.subset (Set.preimage_mono interior_subset)
  have hu : U.Finite := hi'.subset Set.sdiff_subset
  let _ : Fintype B := (ha.subset (show B ⊆ A from Set.sdiff_subset)).fintype
  let o : B := ⟨x,show embedZ x ∈ P from interior_subset hx,fun h => h.2 rfl⟩
  let w := fun i : B => i.val
  have he : P = poly w := by
    have hcv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
    apply Set.Subset.antisymm
    · apply (grid_boundary_span hp).symm.subset.trans
      apply convexHull_mono
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz.1,fun h => hz.2 h.1⟩,rfl⟩
    apply convexHull_min _ hcv
    rintro _ ⟨i,rfl⟩
    exact i.property.1
  refine ⟨B,inferInstance,w,o,hu.toFinset,?_,he,?_,?_,?_,?_⟩
  · intro a b h
    apply Subtype.ext
    funext j
    exact_mod_cast (show (a.val j : ℝ) = (b.val j : ℝ) from congrFun h j)
  · intro i
    rw [marked,←he]
    exact ⟨fun h => Subtype.ext (by_contra fun e => i.property.2 ⟨h,e⟩),by rintro rfl; exact hx⟩
  · intro u h
    rw [Set.Finite.mem_toFinset] at h
    rw [marked,←he]
    exact ⟨h.1,fun i e => i.property.2 (show w i ∈ U from e.symm ▸ h)⟩
  · rw [←Set.ncard_eq_toFinset_card U hu,count_one,Nat.card_coe_set_eq]
    rw [Nat.card_coe_set_eq] at hi
    unfold U
    rw [Set.ncard_sdiff_singleton_of_mem (show x ∈ I from hx),Nat.sub_add_cancel
      (show 1 ≤ I.ncard from hi)]
  rw [←Set.ncard_eq_toFinset_card U hu,count_one,Nat.card_coe_set_eq,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_add_ncard_of_subset
    (show U ⊆ A from fun _ h => (Set.preimage_mono interior_subset) h.1) ha

variable [Fintype α] [DecidableEq α] (B : Cap (embedZ ∘ w) o)

omit [DecidableEq α] in
theorem mark_is_some (x : B.roof) (i : B.marks x.val) : i.val = some (i.val.getD o) := by
  have he : i.val ≠ none := fun e => ((B.mem_roof _).mp x.property).2
    ((B.mem_marks _ _).mp (e ▸ i.property))
  cases hi : i.val with
  | none => exact (he hi).elim
  | some j => rfl

theorem shared_tile (x y : B.roof) (p : Space (Fin d))
    (hx : 0 ≤ (B.tile x).coord p) (hy : 0 ≤ (B.tile y).coord p) :
    shares (B.tile x) (B.tile y) p := by
  let q := tilt (embedZ (w o)) p
  have le (x y : B.roof) (h : 0 ≤ (B.tile x).coord p)
      (j) (hj : j ∈ B.marks x.val) :
      B.D.L j y.val * q (B.dualRow x.val j) ≤ B.D.L j x.val * q (B.dualRow x.val j) :=
    mul_le_mul_of_nonneg_right ((((B.mem_roof _).mp y.property).1.1 j).trans
      (Eq.ge ((B.mem_marks _ _).mp hj))) (h ⟨j,hj⟩)
  intro i hi
  have h : q x.val ≤ q y.val := by
    rw [B.dual_sum ((B.mem_roof _).mp y.property).1 q x,
      B.dual_sum ((B.mem_roof _).mp y.property).1 q y]
    exact sum_le_sum (le y x hy)
  have hj : i.val ∈ B.marks y.val := by
    by_contra hn
    apply h.not_gt
    rw [B.dual_sum ((B.mem_roof _).mp x.property).1 q y,
      B.dual_sum ((B.mem_roof _).mp x.property).1 q x]
    refine sum_lt_sum (le x y hx) ⟨_,i.property,mul_lt_mul_of_pos_right ?_ hi⟩
    rw [show B.D.L i.val x.val = B.h i.val from (B.mem_marks _ _).mp i.property]
    exact lt_of_le_of_ne (((B.mem_roof _).mp y.property).1.1 _) (fun he =>
      hn ((B.mem_marks _ _).mpr he))
  exact ⟨⟨i.val,hj⟩,rfl⟩

theorem interior_support (x : B.roof) (u : Fin d → ℤ) (hu : marked w u)
    (hz : 0 ≤ (B.tile x).coord (vertex u)) :
    ∃ i, marked w ((B.tile x).vertices i) ∧ 0 < (B.tile x).coord (vertex u) i := by
  by_contra h
  let z := (B.tile x).coord (vertex u)
  let S := posRays z
  have hzero (i) (hi : i ∉ S) : z i = 0 := le_antisymm
    (not_lt.mp fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hz i)
  have he : ∑ i ∈ S, z i = 1 := (sum_subset (subset_univ _) (fun i _ => hzero i)).trans
    ((B.tile x).height (vertex u))
  have hv : ∑ i ∈ S, z i • embedZ ((B.tile x).vertices i) = embedZ u := by
    rw [sum_subset (subset_univ _) (fun i _ hi => by rw [hzero i hi,zero_smul])]
    have e := congrArg Prod.snd (reconstruction (B.tile x) (vertex u))
    simp only [Prod.snd_sum,Prod.smul_snd] at e
    exact e
  have hx := ((B.mem_roof _).mp x.property).1.1
  apply Set.disjoint_left.mp (B.boundary x hx) _ hu
  rw [←hv]
  apply (convex_convexHull _ _).sum_mem (fun i _ => hz i) he
  intro i hi
  apply subset_convexHull
  refine ⟨i.val.getD o,⟨?_,fun hm => h ⟨i,hm,(mem_filter.mp hi).2⟩⟩,rfl⟩
  rw [←mark_is_some B x i]
  exact (B.mem_marks _ _).mp i.property

def start : Mesh (liftMap (embedZ ∘ w)) (marked w) where
  X := B.roof
  J x := B.marks x.val
  F := B.tile
  cover _ hp hpos := B.tile_cover B.centre_mem hp hpos
  inside x _ hx := B.tile_contains x hx
  strict _ _ _ := B.tile_unique
  common := shared_tile B
  marked := interior_support B

end AlgebraicLifting.HStarV7
