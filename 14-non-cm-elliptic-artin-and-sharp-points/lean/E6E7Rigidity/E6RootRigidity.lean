import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace E6RootRigidity
abbrev Part := Nat × Nat
def lines (p : List Part) := (p.map Prod.fst).sum
def contacts (p : List Part) := (p.map (fun z => z.1 * z.2)).sum
def entry (v : List Nat) (i : Nat) := v[i]?.getD 0
def bound (v : List Nat) (k : Nat) (z : Part) : Bool :=
  decide (z.1 ≤ k → entry v (k-z.1) + z.1*z.2 ≤ entry v k)
def exactAt (types : List Part) (v : List Nat) (k : Nat) :=
  types.all (bound v k) && types.any (fun z => z.1 ≤ k &&
    entry v (k-z.1) + z.1*z.2 == entry v k)

theorem recurrence (n : Nat) (types : List Part) (v : List Nat)
    (hv : (List.range n).all (fun i => exactAt types v (i+1)) = true)
    (p : List Part) (hp : ∀ z ∈ p, z ∈ types) (hl : lines p ≤ n) :
    contacts p ≤ entry v (lines p) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons z p ih =>
    have H : z.1 + lines p ≤ n := hl
    have hs := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) (by omega)
    change z.1*z.2 + contacts p ≤ entry v (z.1+lines p)
    by_cases hz : z.1 = 0
    · simpa [hz] using hs
    have h := List.all_eq_true.mp hv (z.1+lines p-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega)] at h
    simp only [exactAt,Bool.and_eq_true] at h
    have g := List.all_eq_true.mp h.1 z (hp z (by simp))
    simp only [bound,decide_eq_true_eq] at g
    specialize g (by omega)
    rw [Nat.add_sub_cancel_left] at g
    exact (Nat.add_comm ..).le.trans ((Nat.add_le_add_right hs _).trans g)

def parts6 : List Part := [(1, 0), (3, 2), (6, 4), (10, 6), (15, 8), (21, 10), (28, 12), (36, 14), (12, 8), (20, 12), (30, 16)]
def vector6 : List Nat := [0, 0, 0, 6, 6, 6, 24, 24, 24, 30, 60, 60, 96, 96, 96, 120, 120, 120, 126, 126, 240, 240, 240, 246, 246, 246, 264, 264, 336, 336, 480, 480, 480, 486, 486, 486, 504]

theorem table6 : (List.range 36).all (fun i => exactAt parts6 vector6 (i+1)) = true := by
  decide +kernel

theorem maximum6 (p : List Part) (hp : ∀ z ∈ p, z ∈ parts6) (h : lines p = 36) :
    contacts p ≤ 504 := by
  have e := recurrence _ _ _ table6 p hp h.le
  rw [h] at e
  exact e

def parts7 : List Part := [(1, 0), (3, 2), (6, 4), (10, 6), (15, 8), (21, 10), (28, 12), (36, 14), (45, 16), (55, 18), (12, 8), (20, 12), (30, 16), (42, 20), (56, 24), (36, 20)]
def vector7 : List Nat := [0, 0, 0, 6, 6, 6, 24, 24, 24, 30, 60, 60, 96, 96, 96, 120, 120, 120, 126, 126, 240, 240, 240, 246, 246, 246, 264, 264, 336, 336, 480, 480, 480, 486, 486, 486, 720, 720, 720, 726, 726, 726, 840, 840, 840, 846, 846, 846, 864, 864, 864, 870, 900, 900, 936, 990, 1344, 1344, 1344, 1350, 1350, 1350, 1368, 1368]

theorem table7 : (List.range 63).all (fun i => exactAt parts7 vector7 (i+1)) = true := by
  decide +kernel

theorem maximum7 (p : List Part) (hp : ∀ z ∈ p, z ∈ parts7) (h : lines p = 63) :
    contacts p ≤ 1368 := by
  have e := recurrence _ _ _ table7 p hp h.le
  rw [h] at e
  exact e

theorem ade6 (p : List Part) (g : ℝ)
    (casesADE : (∀ z ∈ p, z ∈ parts6) ∨ p = [(36,20)]) (h : lines p = 36)
    (hw : 216 ≤ g)
    (ht : g ≤ 36 + contacts p*(841/3000:ℝ) + (1260-(contacts p:ℝ))*(22/100)^2) :
    p = [(36,20)] := by
  rcases casesADE with hc|hc
  · have b : (contacts p : ℝ) ≤ 504 := by exact_mod_cast maximum6 _ hc h
    linarith
  · exact hc

theorem ade7 (p : List Part) (g : ℝ)
    (casesADE : (∀ z ∈ p, z ∈ parts7) ∨ p = [(63,32)]) (h : lines p = 63)
    (hw : 567 ≤ g)
    (ht : g ≤ 63+(contacts p:ℝ)*82/300+
      ((3906-(contacts p:ℝ))*198^2+4*198*62*562+248*5000)/1060^2) :
    p = [(63,32)] := by
  rcases casesADE with hc|hc
  · have b : (contacts p : ℝ) ≤ 1368 := by exact_mod_cast maximum7 _ hc h
    linarith
  · exact hc
end E6RootRigidity

#print axioms E6RootRigidity.recurrence
#print axioms E6RootRigidity.table6
#print axioms E6RootRigidity.maximum6
#print axioms E6RootRigidity.table7
#print axioms E6RootRigidity.maximum7
#print axioms E6RootRigidity.ade6
#print axioms E6RootRigidity.ade7
