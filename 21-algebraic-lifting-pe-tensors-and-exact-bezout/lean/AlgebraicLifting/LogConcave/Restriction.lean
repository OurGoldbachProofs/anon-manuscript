import AlgebraicLifting.LogConcave.Propagation
import AlgebraicLifting.LogConcave.Families
import AlgebraicLifting.LogConcave.Diagonal

/-! Pull the index test back to support numbers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


theorem index_congr {α : Type} {C : Set α} {A B : α → α → ℝ}
    (he : ∀ x ∈ C, ∀ y ∈ C, A x y = B x y) :
    IndexOne C A ↔ IndexOne C B := by
  unfold IndexOne
  refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun x =>
    forall_congr' fun hx => forall_congr' fun y => forall_congr' fun hy => ?_
  rw [quad, quad, he u hu u hu, he u hu x hx, he u hu y hy,
    he x hx x hx, he y hy y hy, he x hx y hy]

theorem form_congr {C : Set (ρ → ℝ)} {A B : (ρ → ℝ) → (ρ → ℝ) → ℝ}
    (h : PositiveForm C A) (c : Rays C) (sym : ∀ x y, B x y = B y x)
    (he : ∀ x ∈ C, ∀ y ∈ C, A x y = B x y) :
    PositiveForm C B := by
  refine ⟨sym, fun x hx y hy => (h.pos x hx y hy).trans_eq (he x hx y hy), ?_⟩
  intro x hx y hy u hu t ht
  rw [← he _ (c _ hx _ hu t ht) _ hy, ← he _ hx _ hy,
    ← he _ hu _ hy, h.ray _ hx _ hy _ hu t ht]

variable {m : ℕ} {D : Chamber m ρ}
variable {f : (ρ → ℝ) → Shape (n+2)} {V : Fin n → ρ → ℝ}

def restrictSlots (f : (ρ → ℝ) → Shape (n+2)) (V : Fin n → ρ → ℝ) (x y : ρ → ℝ) : ℝ :=
  slots (fun j => f (V j)) (f x) (f y)

theorem cons_map {α β : Type} (f : α → β) (a : α) (g : Fin n → α) :
    (fun i => f ((Fin.cons a g : Fin (n+1) → α) i)) = Fin.cons (f a) (fun j => f (g j)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem cons_in {α : Type} {C : Set α} {g : Fin n → α} {a : α}
    (ha : a ∈ C) (hg : ∀ j, g j ∈ C) :
    ∀ i, (Fin.cons a g : Fin (n+1) → α) i ∈ C := fun i => Fin.cases ha hg i

theorem restrict_pos (a : LinearBodies D.C f) (hV : ∀ i, V i ∈ D.C) :
    PositiveForm D.C (restrictSlots f V) := by
  refine ⟨fun _ _ => slots_symm _ _ _, ?_, ?_⟩
  · intro x hx y hy
    have h := a.positive ⟨x,hx⟩ _ (cons_in hx (cons_in hy hV))
    rw [cons_map, cons_map] at h
    exact h
  intro x hx y hy z hz t ht
  unfold restrictSlots
  rw [a.add _ _ hx (D.scale hz ht), a.scale _ _ hz ht]
  exact slots_ray (fun i => a.body _ (hV i)) (a.body _ hx) (a.body _ hy) (a.body _ hz) ht.le

theorem restrict_diagonal (a : LinearBodies D.C f) {u : ρ → ℝ} (hu : u ∈ D.C) :
    IndexOne D.C (restrictSlots f (fun _ => u)) := by
  have h := restrict_pos a (V := fun _ => u) (fun _ => hu)
  refine change_reference h h (fun _ hx _ hz _ ht => D.add hx (D.scale hz ht)) hu ?_
  intro x hx y hy he
  apply nonpos_of_mul_nonpos_right _ (h.pos u hu u hu)
  have ht := diagonal_index (i := (0 : Fin (n+2))) (j := Fin.succ 0)
    (Ne.symm (Fin.succ_ne_zero _)) (a.body _ hu) (a.body _ hx) (a.body _ hy)
  simp only [quad, restrictSlots, slots_repeat] at he ⊢
  rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)] at ht
  exact ht

theorem restrict_local (a : LinearBodies D.C f) (hV : ∀ i, V i ∈ D.C)
    (ih : Alexandrov n) {c : ℝ} :
    IndexOne D.C (fun x y => c * restrictSlots f V x y) := by
  intro u hu x hx y hy
  have h := ih _ (fun j => a.body _ (hV j)) _ (a.body _ hu) _ (a.body _ hx) _ (a.body _ hy)
  unfold quad restrictSlots
  unfold quad at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg c)]

end AlgebraicLifting.LogConcave
