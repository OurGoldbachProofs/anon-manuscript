import AlgebraicLifting.HStar.TileNormal

/-! Lattice frames for the upper vertices. The coordinates are evaluations on the dual active basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan Filter Topology
variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {v : α → Fin d → ℝ} {o : α}

namespace Cap
variable (B : Cap v o)

def tileCoords (x : B.roof) : Space (Fin d) →ₗ[ℝ] (B.marks x.val → ℝ) :=
  LinearMap.pi fun i => (LinearMap.applyₗ (B.dualRow x.val i.val)).comp (tilt (v o))

omit [DecidableEq α] in
theorem mark_card (x : B.roof) : Fintype.card (B.marks x.val) = d+1 := by
  have he : (B.marks x.val : Set (Option α)) = active B.D.L B.h x.val :=
    Set.ext (B.mem_marks _)
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ↑(B.marks x.val : Set (Option α)) = _
  rw [he]
  exact active_count B.mem ((B.mem_roof _).mp x.property).1

theorem tile_recover (x : B.roof) (p : Space (Fin d)) :
    liftMap (fun i : B.marks x.val => v (i.val.getD o)) (B.tileCoords x p) = p := by
  obtain ⟨hx,hx'⟩ := (B.mem_roof _).mp x.property
  have hn : none ∉ B.marks x.val := fun h => hx' ((B.mem_marks _ _).mp h)
  have he := B.tilt_sum hx p
  rw [ite_eq_right hn,erase_eq_of_notMem hn,zero_smul,add_zero,← sum_finset_coe] at he
  apply Prod.ext
  · have h := (congrArg Prod.fst he).symm
    simp only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,mul_one] at h
    exact h
  have h := (congrArg Prod.snd he).symm
  simp only [Prod.snd_sum,Prod.smul_snd] at h
  exact h

theorem tile_bijective (x : B.roof) : Function.Bijective (B.tileCoords x) := by
  have hi : Function.Injective (B.tileCoords x) := Function.LeftInverse.injective (B.tile_recover x)
  have hd : Module.finrank ℝ (Space (Fin d)) = Module.finrank ℝ (B.marks x.val → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_pi,
      B.mark_card,Fintype.card_fin,Nat.add_comm]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

variable {a : α → Fin d → ℤ} (A : Cap (embedZ ∘ a) o)

def tile (x : A.roof) : Frame (A.marks x.val) (Fin d) where
  vertices i := a (i.val.getD o)
  coord := LinearEquiv.ofBijective _ (A.tile_bijective x)
  inverse z := by
    obtain ⟨p,rfl⟩ := (A.tile_bijective x).2 z
    exact ((LinearEquiv.ofBijective _ (A.tile_bijective x)).symm_apply_apply p).trans
      (A.tile_recover x p).symm

theorem tile_coordinates (x : A.roof) (p : Space (Fin d)) (i : A.marks x.val) :
    (A.tile x).coord p i = tilt (embedZ (a o)) p (A.dualRow x.val i.val) := rfl

theorem tile_nonzero (x : A.roof) {p : Space (Fin d)}
    (hg : A.transverse (tilt (embedZ (a o)) p)) (i : A.marks x.val) :
    (A.tile x).coord p i ≠ 0 :=
  hg x.val x.property i.val ((A.mem_marks _ _).mp i.property)

theorem tile_cover (ho : embedZ (a o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ a))))
    {p : Space (Fin d)} (hp : p ∈ interior (Ehrhart.cone (liftMap (embedZ ∘ a))))
    (hpos : 0 < p.1) : ∃ x : A.roof, ∀ i, 0 ≤ (A.tile x).coord p i :=
  A.roof_cover ho hp hpos

theorem tile_contains (x : A.roof) {p : Space (Fin d)}
    (hp : ∀ i, 0 ≤ (A.tile x).coord p i) :
    p ∈ Ehrhart.cone (liftMap (embedZ ∘ a)) := by
  let z := (A.tile x).coord p
  have he : liftMap (embedZ ∘ (A.tile x).vertices) z = p :=
    ((A.tile x).inverse z).symm.trans ((A.tile x).coord.symm_apply_apply p)
  have hh : 0 ≤ p.1 := ((sum_nonneg (s := univ) (fun i _ => hp i)).trans_eq
    ((A.tile x).height _))
  have hv := (A.tile x).vertices_exist
  have h' : p ∈ Ehrhart.cone (liftMap (embedZ ∘ (A.tile x).vertices)) := ⟨z,hp,he⟩
  apply (cone_slice _ hh ⟨_,o,rfl⟩ _).mpr
  apply Set.smul_set_mono (convexHull_mono (s := Set.range (embedZ ∘ (A.tile x).vertices)) _)
  · exact (cone_slice _ hh (Set.range_nonempty _) _).mp h'
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val.getD o,rfl⟩

theorem tile_unique {x y : A.roof} {p : Space (Fin d)}
    (hx : ∀ i, 0 < (A.tile x).coord p i) (hy : ∀ i, 0 < (A.tile y).coord p i) : x = y := by
  by_contra h
  have hxy : x.val ≠ y.val := fun e => h (Subtype.ext e)
  have hx' := ((A.mem_roof _).mp x.property).1
  have hy' := ((A.mem_roof _).mp y.property).1
  let q := tilt (embedZ (a o)) p
  have h₁ := A.strict_normal (q := q) hx' (fun i hi => hx ⟨i,hi⟩) hy'.1 hxy.symm
  exact h₁.not_ge (A.strict_normal (q := q) hy' (fun i hi => hy ⟨i,hi⟩) hx'.1 hxy).le

end Cap

end AlgebraicLifting.HStar
