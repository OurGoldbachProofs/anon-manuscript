import AffineShiftedStrip.CartierDeletion.SpectralWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.CartierDeletion.PathEnergy
open Std Lean.Grind SpectralWindow
variable {R : Type} [CommRing R] {α β : Type}

theorem scalar (xs : List α) (f : α → R) (a : R) :
    sm xs (fun i => a*f i) = a*sm xs f ∧ sm xs (fun i => f i*a) = sm xs f*a := by
  induction xs with
  | nil => simp [sm]; grind
  | cons i xs ih =>
    simp only [sm,List.foldr_cons] at ih ⊢
    grind

theorem flat (xs : List α) (a : R) :
    sm xs (fun _ => a) = sm xs (fun _ => (1:R))*a := by
  have h := (scalar xs (fun _ => (1:R)) a).2
  have eq : (fun _ : α => (1:R)*a)=(fun _ => a) := by funext; grind
  rw [eq] at h
  exact h

theorem square_product (x y : C R) : sq (times x y) = sq x * sq y := by
  simp only [sq,times]
  grind

theorem expansion (xs : List α) (v : α → C R) :
    pairs xs (fun i j => sq (v i)+sq (v j)) =
    2*sm xs (fun _ => (1:R))*sm xs (fun i => sq (v i)) := by
  let n := sm xs (fun _ => (1:R))
  let A := sm xs (fun i => sq (v i))
  have h (i : α) : sm xs (fun j => sq (v i)+sq (v j))=n*sq (v i)+A := by
    rw [linear xs (fun _ => sq (v i)) (fun j => sq (v j)),flat]
  unfold pairs
  rw [funext h,linear xs (fun i => n*sq (v i)) (fun _ => A),
    (scalar xs (fun i => sq (v i)) n).1,flat]
  unfold n A
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem nonneg (xs : List α) (v : α → R) (h : ∀ i, 0 ≤ v i) :
    0 ≤ sm xs v := by
  induction xs with
  | nil => simp [sm]
  | cons i xs ih =>
    have hj := h i
    simp only [sm,List.foldr_cons] at ih ⊢
    grind

/-- Orthogonal output bucket: all paths with the same two endpoints
    and the same actual complement frequency are added before squaring. -/
theorem collision (xs : List α) (v : α → C R) :
    sq (total xs v) ≤ sm xs (fun _ => (1:R))*sm xs (fun i => sq (v i)) := by
  have h : pairs xs (fun i j => 2*form (1,0) (v i) (v j)) ≤
      pairs xs (fun i j => sq (v i)+sq (v j)) := by
    unfold pairs
    apply mono
    intro i
    apply mono
    intro j
    have hp := norm_nonneg ((v i).1-(v j).1,(v i).2-(v j).2)
    simp only [sq,form,times,cross] at hp ⊢
    grind
  have e (i : α) := (scalar xs (fun j => form (1,0) (v i) (v j)) 2).1
  rw [expansion] at h
  unfold pairs at h
  rw [funext e, (scalar xs (fun i => sm xs (fun j => form (1,0) (v i) (v j))) 2).1] at h
  have k := polarization xs v (1,0)
  unfold pairs at k
  grind

theorem path_sum (ys : List β) (paths : β → List α) (x y : α → C R) (M : R)
    (h : ∀ j, sm (paths j) (fun _ => (1:R)) ≤ M) :
    sm ys (fun j => sq (total (paths j) (fun i => times (x i) (y i)))) ≤
    M * sm ys (fun j => sm (paths j) (fun i => sq (x i)*sq (y i))) := by
  rw [← (scalar ys (fun j => sm (paths j) (fun i => sq (x i)*sq (y i))) M).1]
  apply mono
  intro j
  have hj := h j
  have hm : 0 ≤ M - sm (paths j) (fun _ => (1:R)) := by grind
  have hp := nonneg (paths j) (fun i => sq (times (x i) (y i)))
    (fun i => norm_nonneg (times (x i) (y i)))
  have b := OrderedRing.mul_nonneg hm hp
  have a := collision (paths j) (fun i => times (x i) (y i))
  simp only [square_product] at a b
  grind

theorem stop (L X Y : R) (hl : 0 < L) (h : L*L*L ≤ X*L+Y) :
    L*L ≤ 2*X ∨ L*L*L ≤ 2*Y := by
  by_cases e : L*L ≤ 2*X
  · exact .inl e
  have p : 0 ≤ L*L-2*X := by grind
  have p' : 0 ≤ L := by grind
  have g := OrderedRing.mul_nonneg p p'
  grind

end AffineShiftedStrip.CartierDeletion.PathEnergy
