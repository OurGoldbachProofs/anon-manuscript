import AlgebraicLifting.HStar.CapInterior

/-! Gluing the local linear forms from stars of interior points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

/-- The closed set of primal directions which expose a face containing x. -/
def directions (B : Cap v o) (x : V d) :=
  {y | normal (v o) y ∈ normalCone (B.D.K B.h) x}

theorem closed_directions (B : Cap v o) (x : V d) : IsClosed (B.directions x) := by
  change IsClosed {y | ∀ z ∈ B.D.K B.h, normal (v o) y z ≤ normal (v o) y x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (normal_continuous _ z) (normal_continuous _ x)

theorem expose (B : Cap v o) (y : Fin d → ℝ) :
    ∃ x ∈ (B.D.K B.h).extremePoints ℝ, y ∈ B.directions x :=
  extreme_max (B.D.body B.mem).compact (B.D.body B.mem).ne (normal (v o) y)

variable [Fintype α]

theorem shared_interior_row (B : Cap v o) {x z : V d}
    (hx : x ∈ B.D.K B.h) (hz : z ∈ B.D.K B.h)
    {y} (hy : y ∈ interior (convexHull ℝ (Set.range v)))
    (hyx : y ∈ B.directions x) (hyz : y ∈ B.directions z) :
    ∃ i, v i ∈ interior (convexHull ℝ (Set.range v)) ∧
      B.D.L (some i) x = B.h (some i) ∧ B.D.L (some i) z = B.h (some i) := by
  let m := (2 : ℝ)⁻¹ • (x + z)
  have he (u : U d) : u m = (u x + u z) / 2 := by
    rw [show m = (2 : ℝ)⁻¹ • (x + z) from rfl,map_smul,smul_eq_mul,map_add,div_eq_inv_mul]
  have hm : m ∈ B.D.K B.h := by
    intro i
    rw [he]
    linarith [hx i,hz i]
  have hn : y ∈ B.directions m := by
    intro p hp
    rw [he]
    linarith [hyx p hp,hyz p hp]
  obtain ⟨i,hi,hi'⟩ := B.interior_row hm hy hn
  rw [he] at hi'
  exact ⟨i,hi,by linarith [hx (some i),hz (some i)],by linarith [hx (some i),hz (some i)]⟩

/-- Labels agreeing where two closed patches meet must agree throughout the interior.
The cover is finite because the cap is cut out by finitely many rows. -/
theorem constant_label (B : Cap v o) (f : V d → V d)
    (h : ∀ x ∈ (B.D.K B.h).extremePoints ℝ, ∀ z ∈ (B.D.K B.h).extremePoints ℝ,
      ∀ y ∈ interior (convexHull ℝ (Set.range v)), y ∈ B.directions x → y ∈ B.directions z →
        f x = f z) :
    ∃ t, ∀ x ∈ (B.D.K B.h).extremePoints ℝ, ∀ y ∈ interior (convexHull ℝ (Set.range v)),
      y ∈ B.directions x → f x = t := by
  classical
  obtain ⟨p,hp,ho⟩ := B.expose (v o)
  let E := (B.D.K B.h).extremePoints ℝ
  let S (T : Set (V d)) := ⋃ x : ↥(E ∩ T), B.directions x.val
  have cl (T : Set (V d)) : IsClosed (S T) := by
    have : Finite ↥(E ∩ T) := (polytope B.mem).1.subset Set.inter_subset_left
    exact isClosed_iUnion_of_finite fun x => B.closed_directions x.val
  let A := {x | f x = f p}
  have cov : interior (convexHull ℝ (Set.range v)) ⊆ S A ∪ S Aᶜ := by
    intro y _
    obtain ⟨x,hx,hy⟩ := B.expose y
    by_cases he : x ∈ A
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨x,hx,he⟩,hy⟩)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x,hx,he⟩,hy⟩)
  refine ⟨f p,fun x hx y hy hxy => ?_⟩
  by_contra hn
  obtain ⟨z,hz,hza,hzb⟩ := isPreconnected_closed_iff.mp
    (convex_convexHull ℝ _).interior.isPreconnected _ _ (cl A) (cl Aᶜ) cov
    ⟨v o,B.centre_mem,Set.mem_iUnion.mpr ⟨⟨p,hp,rfl⟩,ho⟩⟩
    ⟨y,hy,Set.mem_iUnion.mpr ⟨⟨x,hx,hn⟩,hxy⟩⟩
  obtain ⟨⟨a,ha,ha'⟩,hza'⟩ := Set.mem_iUnion.mp hza
  obtain ⟨⟨b,hb,hb'⟩,hzb'⟩ := Set.mem_iUnion.mp hzb
  exact hb' ((h _ ha _ hb _ hz hza' hzb').symm.trans ha')

/-- A linear prescription on each interior star glues to one linear prescription
on all upper rows. The lower truncating row is excluded from the conclusion. -/
theorem glue (B : Cap v o) (w : Option α → ℝ)
    (hw : ∀ i, v i ∈ interior (convexHull ℝ (Set.range v)) →
      ∃ t, ∀ j, MeetsAt B.D B.h (some i) j → B.D.L j t = w j) :
    ∃ t, ∀ j : α, B.D.L (some j) t = w (some j) := by
  let f (x : V d) := candidate B.D.L (active B.D.L B.h x) w
  have aux (i : α) (hi : v i ∈ interior (convexHull ℝ (Set.range v))) :
      ∃ t, ∀ x ∈ (B.D.K B.h).extremePoints ℝ, B.D.L (some i) x = B.h (some i) →
        f x = t ∧ ∀ j ∈ active B.D.L B.h x, B.D.L j t = w j := by
    obtain ⟨t,ht⟩ := hw i hi
    refine ⟨t,fun x hx hi' => ?_⟩
    have hl (j) (hj : j ∈ active B.D.L B.h x) : B.D.L j t = w j :=
      ht j ⟨_,hx.1,hi',hj⟩
    exact ⟨candidate_exact hx _ hl,hl⟩
  obtain ⟨t,ht⟩ := B.constant_label f (by
    intro x hx z hz y hy hyx hyz
    obtain ⟨i,hi,hix,hiz⟩ := B.shared_interior_row hx.1 hz.1 hy hyx hyz
    obtain ⟨_,hu⟩ := aux i hi
    exact (hu _ hx hix).1.trans (hu _ hz hiz).1.symm)
  refine ⟨t,fun j => ?_⟩
  obtain ⟨x,hx,hj,hn⟩ := B.appears j
  obtain ⟨i,hi,hix⟩ := B.roof_interior_row hx hn
  have hy : v i ∈ B.directions x := by
    change normal (v o) (v i) ∈ normalCone (B.D.K B.h) x
    rw [← B.row_some,← tight_iff_normal B.mem hx.1]
    exact hix
  obtain ⟨_,hu⟩ := aux i hi
  rw [← ht _ hx _ hi hy,(hu _ hx hix).1]
  exact (hu _ hx hix).2 _ hj

end AlgebraicLifting.HStar.Cap
