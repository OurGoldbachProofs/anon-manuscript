import AlgebraicLifting.Ehrhart.Shells

/-! Assemble the cone partition into a finite sum of lattice-simplex
polynomials.  The disjointness concerns actual points, including facets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial
variable {α ι : Type} [Fintype ι]

/-- Integer lattice-point count after dilation, in signed coordinates. -/
def count (S : Set (ι → ℝ)) (t : ℕ) :=
  Nat.card {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S}

omit [Fintype ι] in
theorem count_zero {S : Set (ι → ℝ)} (h : S.Nonempty) : count S 0 = 1 := by
  obtain ⟨x,hx⟩ := h
  have he : ∀ z : ι → ℤ, embedZ z ∈ ((0 : ℕ) : ℝ) • S ↔ z = 0 := by
    intro z
    rw [Nat.cast_zero]
    constructor
    · rintro ⟨_,_,hz⟩
      simp only [zero_smul] at hz
      exact funext fun i => Int.cast_injective (α := ℝ)
        (by simpa [embedGrid] using (congrFun hz i).symm)
    rintro rfl
    exact Set.mem_smul_set.mpr ⟨x,hx,by ext; simp [embedGrid]⟩
  simp only [count,he]
  simp

variable [LinearOrder α] [Fintype α] {v : α → ι → ℤ}

abbrev LCells (v : α → ι → ℤ) := Cells (liftMap (embedZ ∘ v))

instance cellsFintype (v : α → ι → ℤ) : Fintype (LCells v) := Fintype.ofFinite _

def frameOf (c : LCells v) : Frame c.val ι where
  vertices i := v i
  coord := coords c
  inverse z := by
    rw [coords_symm]
    apply Prod.ext
    · change ∑ i, extend c.val z i = ∑ i, z i
      rw [← sum_subset (subset_univ c.val) (fun i _ hi => extend_zero _ _ _ hi),
        ← sum_finset_coe]
      exact sum_congr rfl fun i _ => extend_apply _ _ _
    change ∑ i, extend c.val z i • embedZ (v i) = ∑ i, z i • embedZ (v i)
    rw [← sum_subset (subset_univ c.val) (fun i _ hi => by rw [extend_zero _ _ _ hi,zero_smul]),
      ← sum_finset_coe]
    exact sum_congr rfl fun i _ => by rw [extend_apply]

variable {q : Space ι}

theorem slice_finite (h : transverse (liftMap (embedZ ∘ v)) q) (c : LCells v) (t : ℕ) :
    Finite ((frameOf c).Slice (coords c q) t) :=
  Finite.of_equiv _ ((frameOf c).split (h.2 c) t).some

theorem count_partition (hg : transverse (liftMap (embedZ ∘ v)) q) (t : ℕ)
    (S : Set (ι → ℝ)) (hS : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • S ↔
      ∃ c : LCells v, occupies c q ((t : ℝ),embedZ z)) :
    count S t = ∑ c : LCells v, Nat.card ((frameOf c).Slice (coords c q) t) := by
  let T := fun c : LCells v => (frameOf c).Slice (coords c q) t
  let _ : ∀ c, Finite (T c) := fun c => slice_finite hg c t
  have ht {y : Grid ι} (hy : y.1 = (t : ℤ)) : castGrid y = ((t : ℝ),embedZ y.2) :=
    Prod.ext (by change (y.1 : ℝ) = t; rw [hy,Int.cast_natCast]) rfl
  let f : (Σ c, T c) → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S} := fun ⟨c,y⟩ =>
    ⟨y.val.2,(hS _).mpr ⟨c,by rw [← ht y.property.1]; exact y.property.2⟩⟩
  rw [← Nat.card_sigma (β := T)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨c,y⟩ ⟨d,z⟩ he
    have he' : y.val = z.val :=
      Prod.ext (y.property.1.trans z.property.1.symm) (congrArg Subtype.val he)
    have hcy : occupies c q (castGrid y.val) := y.property.2
    rw [he'] at hcy
    have hcd := hcy.unique (d := d) z.property.2
    subst d
    rw [show y = z from Subtype.ext he']
  rintro ⟨z,hz⟩
  obtain ⟨c,hc⟩ := (hS _).mp hz
  exact ⟨⟨c,⟨(t,z),rfl,by
    change occupies c q (castGrid ((t : ℤ),z))
    rw [ht rfl]
    exact hc⟩⟩,rfl⟩

/-- Sum over the lexicographic half-open triangulation. -/
def poly (v : α → ι → ℤ) (q : Space ι) : ℝ[X] :=
  ∑ c : LCells v, (frameOf c).poly (coords c q)

theorem poly_degree (v : α → ι → ℤ) (q : Space ι) :
    (poly v q).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => Frame.poly_degree _ _

theorem ehrhart_range (v : α → ι → ℤ)
    (hi : (interior (convexHull ℝ (Set.range (embedZ ∘ v)))).Nonempty) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι ∧
      (∀ t : ℕ, p.eval (t : ℝ) = count (convexHull ℝ (Set.range (embedZ ∘ v))) t) ∧
      ∀ t : ℕ, 0 < t → p.eval (-(t : ℝ)) =
        (-1 : ℝ)^Fintype.card ι * count (interior (convexHull ℝ (Set.range (embedZ ∘ v)))) t := by
  let w := embedZ ∘ v
  let S := convexHull ℝ (Set.range w)
  let A := liftMap w
  obtain ⟨x,hx⟩ := hi
  have hn : (Set.range w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,convexHull_empty,interior_empty] at hx
    exact hx
  have hC : (interior (cone A ∩ {y | 0 < y.1})).Nonempty := by
    rw [interior_inter]
    refine ⟨(1,x),(cone_open_slice w one_pos x).mpr (by rw [one_smul]; exact hx),?_⟩
    exact mem_interior_iff_mem_nhds.mpr ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < 1 from one_pos))
  obtain ⟨q,hq,hg⟩ := exists_transverse A hC
  rw [interior_inter] at hq
  have hp : 0 < q.1 := interior_subset hq.2
  refine ⟨poly v q,poly_degree _ _,?_,?_⟩
  · intro t
    have h : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • S ↔
        ∃ c : LCells v, occupies c q ((t : ℝ),embedZ z) := fun z =>
      (cone_slice w (Nat.cast_nonneg t) hn (embedZ z)).symm.trans
        (closed_partition (compact_lifts w) hq.1 hg _)
    rw [count_partition hg t S h,poly,eval_finsetSum,Nat.cast_sum]
    apply sum_congr rfl
    intro c _
    apply (frameOf c).eval_closed (hg.2 c)
    by_contra! hneg
    have hh : (∑ i, (frameOf c).coord q i) ≤ 0 := sum_nonpos fun i _ => hneg i
    rw [(frameOf c).height] at hh
    exact hp.not_ge hh
  intro t ht
  have h : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • interior S ↔
      ∃ c : LCells v, occupies c (-q) ((t : ℝ),embedZ z) := fun z =>
    (cone_open_slice w (Nat.cast_pos.mpr ht) (embedZ z)).symm.trans
      (interior_partition (compact_lifts w) hq.1 hg _)
  rw [count_partition hg.neg t (interior S) h,poly,eval_finsetSum,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [map_neg]
  exact (frameOf c).eval_negative (hg.2 c) ht

end AlgebraicLifting.Ehrhart
