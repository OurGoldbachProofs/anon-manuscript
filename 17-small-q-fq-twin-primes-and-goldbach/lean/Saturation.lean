import CriticalEuler
import PathEnergy
import MonicExample

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

namespace Saturation
open Std Lean.Grind SpectralWindow
variable {R : Type} [CommRing R] {α : Type}

theorem numerator (d : R) : d*d-d=d*(d-1) := by grind

theorem sign (z : R) (k : Nat) (h : z^(2*k)= -1) :
    z^((2*k)*(2*(k+1)))=1 := by
  suffices h' : ∀ n : Nat, z^((2*k)*(2*n))=1 from h' (k+1)
  intro n
  induction n with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero]
  | succ n ih =>
    rw [show 2*k*(2*(n+1))=2*k*(2*n)+2*k+2*k by grind,
        Semiring.pow_add,Semiring.pow_add,h,ih]
    grind

theorem scaled (xs : List α) (f : α → C R) (c : C R) :
    total xs (fun x => times c (f x)) = times c (total xs f) := by
  induction xs with
  | nil => simp [total, sm, times]; grind
  | cons x xs ih =>
    simp only [total,sm,times,List.foldr_cons,Prod.mk.injEq] at ih ⊢
    grind

theorem orbit (xs : List α) (p : Nat → α → C R) (a : Nat)
    (add : ∀ i j x, p (i+j) x=times (p i x) (p j x))
    (common : ∀ x ∈ xs, p a x=(-1,0)) (base : total xs (p 1)=(0,0)) (r : Nat) :
    total xs (p (r*a+1))=(0,0) := by
  induction r with
  | zero => simpa using base
  | succ r ih =>
    rw [show (r+1)*a+1=a+(r*a+1) by grind]
    have eq (ys : List α) (sub : ∀ x ∈ ys, p a x=(-1,0)) :
        total ys (p (a+(r*a+1))) =
        total ys (fun x => times (-1,0) (p (r*a+1) x)) := by
      induction ys with
      | nil => rfl
      | cons x ys k =>
        have h := k (fun y hy => sub y (by simp [hy]))
        have b : p (a+(r*a+1)) x=times (-1,0) (p (r*a+1) x) :=
          (add _ _ x).trans (by rw [sub x (by simp)])
        simp only [total,sm,List.foldr_cons,Prod.mk.injEq] at h ⊢
        rw [b,h.1,h.2]
        exact ⟨rfl,rfl⟩
    rw [eq xs common,scaled,ih]
    simp [times]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem extremal (xs : List α) (f : α → C R) (unit : ∀ i, sq (f i)=1)
    (sat : (total xs f).1=sm xs (fun _ => -1)) : ∀ x ∈ xs, f x=(-1,0) := by
  have all (i : α) : -1 ≤ (f i).1 := by
    have h := phase_le_one (f i) (-1,0) (unit i) (by unfold sq; grind)
    simp only [cross] at h
    grind
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := mono xs (fun _ => -1) (fun i => (f i).1) all
    have l := all x
    simp only [total, sm, List.foldr_cons] at h sat ih
    have e : (f x).1= -1 := by grind
    have m : (f x).2=0 := by
      have t := unit x
      unfold sq at t
      rw [e] at t
      by_cases pos : 0 < (f x).2
      · have := OrderedRing.mul_pos pos pos
        grind
      by_cases neg : 0 < -(f x).2
      · have := OrderedRing.mul_pos neg neg
        grind
      grind
    have head : f x=(-1,0) := Prod.ext e m
    have tail := ih (by grind)
    simp only [List.mem_cons]
    grind

theorem obstruction (xs : List α) (p : Nat → α → C R) (a : Nat)
    (add : ∀ i j x, p (i+j) x=times (p i x) (p j x))
    (unit : ∀ i, sq (p a i)=1)
    (sat : (total xs (p a)).1=sm xs (fun _ => -1))
    (base : total xs (p 1)=(0,0)) (r : Nat) :
    total xs (p (r*a+1))=(0,0) :=
  orbit xs p a add (extremal xs (p a) unit sat) base r

theorem scale (c a : R) (lo : 1 < c) (hi : c < 2) (mid : 8*a=c+2) :
    c < 4*a ∧ 2*a < 1 ∧ c < 2 ∧ 0 < a := by grind

theorem margin (d a K r : Nat) (ha : 0 < a) (hK : 2*a ≤ K)
    (div : d=r*a) : 2*d+2*a+1=(r+1)*(2*a)+1 ∧
      2*d+2*a ≤ 2*d+K ∧ 2*d+2*a+1 ≤ 2*d+3*a := by
  constructor
  · grind
  · omega

end Saturation
