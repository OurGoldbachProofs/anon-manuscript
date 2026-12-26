import AlgebraicLifting.LogConcave.Restriction
import AlgebraicLifting.LogConcave.FacetFormula

/-! Replace one fixed polytope. The coefficients of the support-number
linear form are mixed volumes in one dimension less. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable {D : Chamber (n+2) ρ} {V : Fin n → ρ → ℝ}
variable {u v : ρ → ℝ}

theorem front_eq (D : Chamber (n+2) ρ) (V : Fin n → ρ → ℝ) (u x y : ρ → ℝ) :
    restrictSlots D.K (Fin.cons u V) x y =
      mixedVolume (Fin.cons (D.K u) (fun j => D.K
        ((Fin.cons x (Fin.cons y V) : Fin (n+2) → ρ → ℝ) j))) := by
  rw [restrictSlots, cons_map, slots_front, cons_map, cons_map]

theorem rotate_eq (D : Chamber (n+2) ρ) (V : Fin n → ρ → ℝ) (u x y : ρ → ℝ) :
    restrictSlots D.K (Fin.cons u V) x y =
      restrictSlots D.K (Fin.cons x V) u y := by
  rw [restrictSlots, restrictSlots, cons_map, cons_map, slots_exchange]

variable [Fintype ρ]

set_option maxHeartbeats 700000 in
theorem replace_front (ih : Alexandrov n) (hu : u ∈ D.C) (hv : v ∈ D.C)
    (hV : ∀ i, V i ∈ D.C) (h : IndexOne D.C (restrictSlots D.K (Fin.cons u V))) :
    IndexOne D.C (restrictSlots D.K (Fin.cons v V)) := by
  obtain ⟨c,f,hc,hf,ha,hs,hm⟩ := facet_formula D ⟨u,hu⟩
  have a (i) : LinearBodies D.C (f i) :=
    ⟨fun x hx => (hf i x hx).1, fun x hx => (hf i x hx).2, ha i, hs i⟩
  let G := fun i x y => c i * restrictSlots (f i) V x y
  have he (w) (hw : w ∈ D.C) (x) (hx : x ∈ D.C) (y) (hy : y ∈ D.C) :
      restrictSlots D.K (Fin.cons w V) x y = assemble G w x y := by
    rw [front_eq, hm _ _ hw (cons_in hx (cons_in hy hV))]
    apply sum_congr rfl
    intro i _
    rw [cons_map, cons_map]
    rfl
  have ha' (w) (hw : w ∈ D.C) : PositiveForm D.C (assemble G w) := by
    apply form_congr (restrict_pos D.family (cons_in hw hV))
      (fun _ hx _ hz _ ht => D.add hx (D.scale hz ht)) _ (he w hw)
    intro x y
    apply sum_congr rfl
    intro i _
    unfold G restrictSlots
    rw [slots_symm]
  apply (index_congr (he v hv)).mpr
  refine propagate hu hv ha' (fun i => restrict_local (a i) hV ih) ?_ ?_
    ((index_congr (he u hu)).mp h)
  · exact fun i w hw => mul_pos (hc i) ((restrict_pos (a i) hV).pos w hw w hw)
  intro w hw z hz x hx
  rw [← he w hw z hz x hx, ← he z hz w hw x hx, rotate_eq]

end AlgebraicLifting.LogConcave
