import AlgebraicLifting.PolytopeEuler.Simplicial
import AlgebraicLifting.HStar.Hibi

/-! Lift the vertices and one interior point to the truncated fan of
affine minorants. Each roof vertex carries exactly one interior row. -/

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


abbrev Index (s : Finset (Fin d → ℝ)) := Option ↥s
abbrev Row (s : Finset (Fin d → ℝ)) := Option (Index s)

def point (s : Finset (Fin d → ℝ)) (o : (Fin d → ℝ)) (i : Index s) := Option.elim i o Subtype.val
abbrev TopFan (s : Finset (Fin d → ℝ)) (o : (Fin d → ℝ)) := Cap (point s o) none

def Projected (s : Finset (Fin d → ℝ)) (o : (Fin d → ℝ)) (r : Row s) := point s o (r.getD none)

def decode (o : (Fin d → ℝ)) (T : Finset (Row s)) := T.image (Projected s o)

def labels (s : Finset (Fin d → ℝ)) (o : (Fin d → ℝ)) (a : Finset (Fin d → ℝ)) :=
  univ.filter fun r : Row s => Projected s o r ∈ a

def outer (B : TopFan s o) (x : V d) :=
  univ.filter fun r : Row s => r ≠ none ∧ r ≠ some none ∧ r ∈ active B.D.L B.h x

structure Context (s : Finset (Fin d → ℝ)) (o : (Fin d → ℝ)) : Prop where
  simp : Simplicial s
  hi : o ∈ interior (convexHull ℝ (s : Set (Fin d → ℝ)))
  pos : 0 < d

variable {B : TopFan s o} {x : V d} {i : Row s}

theorem mem_outer : i ∈ outer B x ↔ i ≠ none ∧ i ≠ some none ∧ i ∈ active B.D.L B.h x :=
  by simp [outer]

theorem mem_labels : i ∈ labels s o a ↔ Projected s o i ∈ a := by simp [labels]

theorem Context.out (h : Context s o) (y) (hy : y ∈ s) :
    y ∉ interior (convexHull ℝ (s : Set (Fin d → ℝ))) :=
  vertex_outside h.simp.reduced (by rw [dim_full ⟨_,h.hi⟩,finrank_pi,Fintype.card_fin]; exact h.pos) hy

theorem Context.center (h : Context s o) : o ∉ s := fun he => h.out _ he h.hi

theorem Context.distinct (h : Context s o) : Function.Injective (point s o) := by
  rintro (_|i) (_|j) e
  · rfl
  · exact (h.center ((show o = j.val from e).symm ▸ j.property)).elim
  · exact (h.center ((show i.val = o from e) ▸ i.property)).elim
  exact congrArg some (Subtype.ext e)

theorem Context.hull (h : Context s o) :
    convexHull ℝ (Set.range (point s o)) = convexHull ℝ (s : Set (Fin d → ℝ)) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull _ _)) (convexHull_mono ?_)
  · rintro _ ⟨_|j,rfl⟩
    · exact interior_subset h.hi
    exact subset_convexHull ℝ _ j.property
  exact fun y hy => ⟨some ⟨y,hy⟩,rfl⟩

theorem Context.exists_cap (h : Context s o) : Nonempty (TopFan s o) :=
  Cap.nonempty h.distinct (by rw [h.hull]; exact h.hi)

theorem Context.roof_center (h : Context s o) (hx : x ∈ B.roof) :
    some none ∈ active B.D.L B.h x := by
  obtain ⟨hx,hx'⟩ := (B.mem_roof _).mp hx
  obtain ⟨_|i,hi,he⟩ := B.roof_interior_row hx hx'
  · exact he
  rw [h.hull] at hi
  exact (h.out _ i.property hi).elim

theorem outer_eq (hx : x ∈ B.roof) :
    outer B x = (B.marks x).erase (some none) := by
  ext i
  rw [mem_outer,mem_erase,B.mem_marks]
  exact ⟨fun t => t.2,fun t => ⟨fun e => ((B.mem_roof _).mp hx).2 (e ▸ t.2),t⟩⟩

theorem Context.outer_card (h : Context s o) (hx : x ∈ B.roof) : (outer B x).card = d := by
  have he := active_count B.mem ((B.mem_roof _).mp hx).1
  have hm : B.marks x = (active B.D.L B.h x).toFinset := by
    ext i
    rw [B.mem_marks,Set.mem_toFinset]
  have hc : (B.marks x).card = d + 1 := by
    rw [hm,Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact he
  rw [outer_eq hx,card_erase_of_mem ((B.mem_marks _ _).mpr (h.roof_center hx)),hc,
    Nat.add_sub_cancel]

theorem Context.boundary_outer (h : Context s o) (hx : x ∈ B.D.K B.h) :
    decode o (outer B x) ∈ boundary s := by
  have hd := B.boundary x hx
  rw [h.hull] at hd
  refine h.simp.of_disjoint ⟨_,h.hi⟩ ?_ (Disjoint.mono_left (convexHull_mono ?_) hd)
  · intro y hy
    obtain ⟨_|(_|j),hr,rfl⟩ := mem_image.mp hy
    · exact ((mem_outer.mp hr).1 rfl).elim
    · exact ((mem_outer.mp hr).2.1 rfl).elim
    exact j.property
  intro y hy
  obtain ⟨_|(_|j),hr,rfl⟩ := mem_image.mp hy
  · exact ((mem_outer.mp hr).1 rfl).elim
  · exact ((mem_outer.mp hr).2.1 rfl).elim
  exact ⟨some j,⟨(mem_outer.mp hr).2.2,h.out _ j.property⟩,rfl⟩

theorem decode_labels (o : (Fin d → ℝ)) (ha : a ⊆ s) : decode o (labels s o a) = a := by
  ext y
  refine ⟨?_,fun hy => mem_image.mpr ⟨some (some ⟨y,ha hy⟩),mem_labels.mpr hy,rfl⟩⟩
  intro hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact mem_labels.mp hi

theorem Context.proper (h : Context s o) (ha : a ⊆ s) (hi : i ∈ labels s o a) :
    i ≠ none ∧ i ≠ some none :=
  ⟨fun e => h.center (ha (mem_labels.mp (e ▸ hi : none ∈ labels s o a))),
    fun e => h.center (ha (mem_labels.mp (e ▸ hi : some none ∈ labels s o a)))⟩

theorem Context.unlabel (h : Context s o) {T : Finset (Row s)} (hn : none ∉ T) :
    Set.InjOn (Projected s o) (T : Set (Row s)) := by
  rintro (_|i) hi (_|j) hj he
  · exact (hn hi).elim
  · exact (hn hi).elim
  · exact (hn hj).elim
  exact congrArg some (h.distinct he)

theorem Context.label_size (h : Context s o) (ha : a ⊆ s) :
    (labels s o a).card = a.card := by
  have hn : none ∉ labels s o a := fun hi => (h.proper ha hi).1 rfl
  have he : (decode o (labels s o a)).card = _ := card_image_iff.mpr (h.unlabel hn)
  rw [decode_labels _ ha] at he
  exact he.symm

theorem Context.labels_decode (h : Context s o) {T : Finset (Row s)} (hs : T ⊆ outer B x) :
    labels s o (decode o T) = T := by
  ext i
  rw [mem_labels]
  refine ⟨?_,mem_image_of_mem _⟩
  intro hi
  obtain ⟨j,hj,he⟩ := mem_image.mp hi
  have hj' := mem_outer.mp (hs hj)
  have hi' : i ≠ none := by
    rintro rfl
    rcases j with _|(_|j)
    · exact hj'.1 rfl
    · exact hj'.2.1 rfl
    exact h.center ((show j.val = o from he) ▸ j.property)
  have hn : none ∉ insert i T := fun hn => (mem_insert.mp hn).elim
    hi'.symm (fun he => (mem_outer.mp (hs he)).1 rfl)
  exact (h.unlabel hn (mem_insert_of_mem hj) (mem_insert_self _ _) he) ▸ hj


end Star
end AlgebraicLifting.PolytopeEuler

