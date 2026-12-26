import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion.SpectralWindow
open Std Lean.Grind
variable {R : Type} [CommRing R] {α β : Type}

def sm (xs : List α) (f : α → R) : R :=
  xs.foldr (fun i s => f i+s) 0

def pairs (xs : List α) (f : α → α → R) : R :=
  sm xs (fun i => sm xs (f i))

theorem linear (xs : List α) (f g : α → R) :
    sm xs (fun i => f i + g i) = sm xs f + sm xs g := by
  induction xs with
  | nil => simp [sm]; grind
  | cons i xs ih =>
    simp only [sm, List.foldr_cons] at ih ⊢
    grind

theorem flip (xs : List α) (ys : List β) (f : α → β → R) :
    sm xs (fun i => sm ys (f i)) = sm ys (fun j => sm xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [sm, List.foldr_cons, List.foldr_nil] at ih ⊢
      grind
  | cons i xs ih =>
    have eq := linear ys (f i) (fun j => sm xs (fun x => f x j))
    simp only [sm, List.foldr_cons] at ih eq ⊢
    grind

theorem through (xs : List α) (ys : List β) (f : α → β → β → R) :
    sm xs (fun i => pairs ys (f i)) =
    pairs ys (fun j k => sm xs (fun i => f i j k)) := by
  unfold pairs
  rw [flip]
  exact congrArg (sm ys) (funext fun j => flip xs ys (fun i k => f i j k))

theorem interchange (xs : List α) (ys : List β) (f : α → α → β → β → R) :
    pairs xs (fun i j => pairs ys (f i j)) =
    pairs ys (fun a b => pairs xs (fun i j => f i j a b)) := by
  have eq := funext (fun i => through xs ys (f i))
  change sm xs (fun i => sm xs (fun j => pairs ys (f i j))) = _
  rw [eq]
  exact through xs ys (fun i a b => sm xs (fun j => f i j a b))

abbrev C (R : Type) := R × R
def times (z w : C R) : C R := (z.1*w.1-z.2*w.2,z.2*w.1+z.1*w.2)
def cross (z w : C R) : C R := (z.1*w.1+z.2*w.2,z.2*w.1-z.1*w.2)
def form (c x y : C R) : R := (times c (cross x y)).1
def sq (z : C R) : R := z.1*z.1+z.2*z.2
def total (xs : List α) (v : α → C R) : C R :=
  (sm xs (fun i => (v i).1),sm xs (fun i => (v i).2))

theorem right (xs : List α) (f : α → C R) (w x : C R) :
    sm xs (fun j => form w x (f j)) = form w x (total xs f) := by
  induction xs with
  | nil => simp [sm,total,form,times,cross]; grind
  | cons i xs ih =>
    simp only [sm,total,form,times,cross,List.foldr_cons] at ih ⊢
    grind

theorem left (xs : List α) (f : α → C R) (w y : C R) :
    sm xs (fun i => form w (f i) y) = form w (total xs f) y := by
  induction xs with
  | nil => simp [sm,total,form,times,cross]; grind
  | cons i xs ih =>
    simp only [sm,total,form,times,cross,List.foldr_cons] at ih ⊢
    grind

theorem polarization (xs : List α) (f : α → C R) (w : C R) :
    pairs xs (fun i j => form w (f i) (f j)) = w.1*sq (total xs f) := by
  unfold pairs
  rw [funext (fun i => right xs f w (f i)), left]
  unfold form times cross sq
  grind

theorem rearrange (z w a b x y : C R) :
    form (1,0) (times z (cross a b)) (times w (cross x y)) =
    form (cross z w) (cross a x) (cross b y) := by
  simp only [form, times, cross]
  grind

/-- Repeated indices in ts are allowed. With v i a = z_i^a and c i = z_i^N,
    this is the sum over a,b of the square of the trace at N+a-b. -/
def energy (xs : List α) (ts : List β) (v : α → β → C R) (c : α → C R) : R :=
  pairs ts fun a b =>
    sq (total xs (fun i => times (c i) (cross (v i a) (v i b))))

theorem identity (xs : List α) (ts : List β) (v : α → β → C R) (c : α → C R) :
    energy xs ts v c = pairs xs (fun i j =>
        (cross (c i) (c j)).1 * sq (total ts (fun a => cross (v i a) (v j a)))) := by
  let f := fun a b i j =>
    form (cross (c i) (c j)) (cross (v i a) (v j a)) (cross (v i b) (v j b))
  have eq (a b : β) : sq (total xs (fun i => times (c i) (cross (v i a) (v i b)))) =
      pairs xs (f a b) := by
    have e := polarization xs (fun i => times (c i) (cross (v i a) (v i b))) (1,0)
    simp only [rearrange] at e
    change pairs xs (f a b) = 1 * _ at e
    grind
  unfold energy
  rw [funext (fun a => funext (eq a)), interchange]
  exact congrArg (pairs xs) (funext fun i => funext fun j =>
    polarization ts (fun a => cross (v i a) (v j a)) (cross (c i) (c j)))

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mono (xs : List α) (f g : α → R) (h : ∀ i, f i ≤ g i) :
    sm xs f ≤ sm xs g := by
  induction xs with
  | nil => simp [sm]
  | cons i xs ih =>
    have hi := h i
    simp only [sm, List.foldr_cons] at ih ⊢
    grind

theorem norm_nonneg (x : C R) : 0 ≤ sq x := by
  have s (y : R) : 0 ≤ y*y := by
    by_cases h : 0 ≤ y
    · exact OrderedRing.mul_nonneg h h
    · have j : 0 ≤ -y := by grind
      have n := OrderedRing.mul_nonneg j j
      grind
  have ha := s x.1
  have hb := s x.2
  unfold sq
  grind

theorem phase_le_one (x y : C R) (hx : sq x=1) (hy : sq y=1) :
    (cross x y).1 ≤ 1 := by
  have hs := norm_nonneg (x.1-y.1,x.2-y.2)
  simp only [sq, cross] at hx hy hs ⊢
  grind

/-- Shift domination for arbitrary finite phase samples, including
    the normalized Fejer window after division by its width. -/
theorem fejer (xs : List α) (ts : List β) (v : α → β → C R) (c : α → C R)
    (hc : ∀ i, sq (c i)=1) :
    energy xs ts v c ≤ energy xs ts v (fun _ => (1,0)) := by
  rw [identity,identity]
  unfold pairs
  apply mono
  intro i
  apply mono
  intro j
  have h := phase_le_one (c i) (c j) (hc i) (hc j)
  have h' : 0 ≤ 1-(cross (c i) (c j)).1 := by grind
  have g := OrderedRing.mul_nonneg h'
    (norm_nonneg (total ts (fun a => cross (v i a) (v j a))))
  have y : (cross ((1:R),0) (1,0)).1=1 := by unfold cross; grind
  rw [y]
  grind

end AffineShiftedStrip.CartierDeletion.SpectralWindow
