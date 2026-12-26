import AlgebraicLifting.LogConcave.ChamberIndex
import AlgebraicLifting.LogConcave.FanRegularization
import AlgebraicLifting.LogConcave.GridExtension

/-! Regularize a finite family at once, remove the common summand by right
continuity, then use translated lattice envelopes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


theorem slots_right {F : Fin n → Shape (n+2)} {P Q T : Shape (n+2)}
    (h : ∀ j, Body (F j)) (p : Body P) (q : Body Q) (a : Body T) :
    Tendsto (fun t : ℝ => slots (fun j => F j + t • T) (P + t • T) (Q + t • T))
      (𝓝[>] 0) (𝓝 (slots F P Q)) := by
  refine (mixed_right _ _ (cons_bodies (cons_bodies h q) p) (fun _ => a)).congr' ?_
  apply Eventually.of_forall
  intro t
  unfold slots
  apply congrArg (mixedVolume (ι := Fin (n+2)))
  funext k
  refine Fin.cases rfl (fun j => ?_) k
  exact Fin.cases rfl (fun _ => rfl) j

theorem poly_index (ih : Alexandrov n) (F : Fin (n+1) → Shape (n+3))
    (hF : ∀ j, FinitePoly (F j)) : IndexOne {P | FinitePoly P} (slots F) := by
  intro R r P p Q q
  change FinitePoly R at r
  change FinitePoly P at p
  change FinitePoly Q at q
  let W : Fin (n+4) → Shape (n+3) := Fin.cons R (Fin.cons P (Fin.cons Q F))
  have hw : ∀ j, FinitePoly (W j) :=
    cons_in (C := {A | FinitePoly A}) r (cons_in p (cons_in q hF))
  obtain ⟨ρ, inst, D, T, a, ht⟩ := regularize W (fun i => (hw i).1) (fun i => (hw i).2)
  have h (j) := (hF j).body
  unfold quad
  refine le_of_tendsto_of_tendsto
    ((slots_right h r.body r.body a).mul
      (((slots_right h p.body p.body a).add (slots_right h q.body q.body a)).sub
        ((slots_right h p.body q.body a).const_mul 2)))
    (((slots_right h r.body p.body a).sub (slots_right h r.body q.body a)).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  choose v hv he using ht t ht'
  let V := fun j : Fin (n+1) => v j.succ.succ.succ
  have hm := chamber_index ih D (V := V) (fun j => hv j.succ.succ.succ)
    _ (hv 0) _ (hv (Fin.succ 0)) _ (hv (Fin.succ (Fin.succ 0)))
  simp only [quad, restrictSlots, V, he] at hm
  exact hm

theorem all_dimensions (n : ℕ) : Alexandrov n := by
  induction n with
  | zero => exact plane
  | succ n ih => exact grid_extension (poly_index ih)

end AlgebraicLifting.LogConcave
