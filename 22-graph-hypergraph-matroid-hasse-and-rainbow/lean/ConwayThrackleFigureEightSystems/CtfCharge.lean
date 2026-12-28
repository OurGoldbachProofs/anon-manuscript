import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

structure Neighbours where
  d : Nat
  h : Nat
  o : Nat
  t : Nat
  u : Nat
  a : Nat
  b : Nat
  c : Nat
  k : Nat

structure Transition where
  left : Nat
  right : Nat
  blank : Nat

def LegalTransition (g : Transition) : Prop :=
  g.left ≤ 12 ∧ g.right ≤ 12 ∧ 26 ≤ g.left + 2*g.blank + g.right

def bill (L : List Transition) (f : Transition → Nat) := (L.map f).sum

theorem gap_sum (L : List Transition) (legal : ∀ g ∈ L, LegalTransition g) :
    bill L (fun g => 13 - g.left) + bill L (fun g => 13 - g.right) ≤
    2 * bill L Transition.blank := by
  induction L with
  | nil => simp [bill]
  | cons a L ih =>
    obtain ⟨l,r,h⟩ := legal a (List.mem_cons_self ..)
    specialize ih (fun g hg => legal g (List.mem_cons_of_mem _ hg))
    simp only [bill, List.map_cons, List.sum_cons] at ih ⊢
    omega

def reserve (F : Neighbours) := 7*F.a + 5*F.b + 3*F.c + F.k

theorem gap_budget (L : List Transition) (F : Neighbours)
    (legal : ∀ g ∈ L, LegalTransition g)
    (depart : reserve F ≤ bill L (fun g => 13 - g.left))
    (arrive : reserve F ≤ bill L (fun g => 13 - g.right))
    (disjoint : F.h + F.o + F.t + F.u + bill L Transition.blank ≤ F.d) :
    F.h + F.o + F.t + F.u + 7*F.a + 5*F.b + 3*F.c + F.k ≤ F.d := by
  have s := gap_sum L legal
  unfold reserve at depart arrive
  omega

structure Packing (F : Neighbours) : Prop where
  long : 14 ≤ F.d
  even : F.d % 2 = 0
  capacity : F.h + F.o + F.t + F.u ≤ F.d
  hex : F.h ≤ 6 * F.a
  oct : F.o ≤ 8 * F.b
  dec : F.t ≤ 10 * F.c
  dod : F.k = 0 → F.u = 0
  noHex : F.d < 18 → F.h = 0
  noOct : F.d < 18 → F.o = 0
  noDec : F.d < 16 → F.t = 0
  limit18 : F.d = 18 → F.h ≤ 3 * F.a
  limit20 : F.d = 20 → F.h ≤ 5 * F.a
  gap : 2 ≤ F.a + F.b + F.c + F.k →
    F.h + F.o + F.t + F.u + 7 * F.a + 5 * F.b + 3 * F.c + F.k ≤ F.d

def cost (F : Neighbours) : Nat := 200 * F.h + 105 * F.o + 48 * F.t + 10 * F.u

set_option maxHeartbeats 1200000 in
theorem sharp_loss (F : Neighbours) (h : Packing F) : 2280 + cost F ≤ 180 * F.d := by
  unfold cost
  rcases h with ⟨hl, he, hc, hh, ho, ht, hu, x, y, z, m, n, q⟩
  have hhD : F.u = 0 ∨ 1 ≤ F.k := by omega
  by_cases g : 2 ≤ F.a + F.b + F.c + F.k
  · specialize q g
    by_cases d : F.d ≤ 16
    · have := x (by omega)
      have := y (by omega)
      by_cases dc : F.d < 16
      · specialize z dc
        omega
      · omega
    by_cases e : F.d = 18
    · specialize m e
      by_cases a : F.a = 0 <;> by_cases aa : F.a ≤ 1 <;> by_cases b : F.b = 0 <;> by_cases bb : F.b ≤ 1 <;> by_cases c : F.c = 0 <;> omega
    by_cases f : F.d = 20
    · specialize n f
      by_cases a : F.a ≤ 1 <;> by_cases aa : F.a = 0 <;> by_cases b : F.b = 0 <;> by_cases c : F.c = 0 <;> omega
    by_cases a : 2 ≤ F.a
    · omega
    by_cases b : F.b = 0 <;> omega
  · by_cases d : F.d < 18
    · specialize x d
      specialize y d
      by_cases dc : F.d < 16
      · specialize z dc
        omega
      · omega
    by_cases e : F.d = 18
    · specialize m e
      omega
    omega

theorem equality_example :
    let F : Neighbours := ⟨26, 12, 0, 0, 0, 2, 0, 0, 0⟩
    Packing F ∧ 2280 + cost F = 180 * F.d := by
  dsimp
  constructor
  · constructor <;> decide
  · decide

def total (w : Neighbours → Nat) (L : List Neighbours) : Nat :=
  (L.map w).sum

theorem pool_loss (L : List Neighbours) (h : ∀ F ∈ L, Packing F) :
    2280 * L.length + 200 * total Neighbours.h L + 105 * total Neighbours.o L +
      48 * total Neighbours.t L + 10 * total Neighbours.u L ≤ 180 * total Neighbours.d L := by
  induction L with
  | nil => simp [total]
  | cons F L ih =>
    have hl := sharp_loss F (h F (List.mem_cons_self ..))
    specialize ih fun G g => h G (List.mem_cons_of_mem _ g)
    unfold cost at hl
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

structure FaceData (L : List Neighbours) (h o t u m f : Nat) : Prop where
  pack : ∀ F ∈ L, Packing F
  hex : total Neighbours.h L = 6 * h
  oct : total Neighbours.o L = 8 * o
  dec : total Neighbours.t L = 10 * t
  dod : total Neighbours.u L = 12 * u
  sides : 2 * m = total Neighbours.d L + 6 * h + 8 * o + 10 * t + 12 * u
  count : f = L.length + h + o + t + u

theorem mean_38_thirds {L : List Neighbours} {h o t u m f : Nat}
    (H : FaceData L h o t u m f) : 38 * f ≤ 6 * m := by
  have s := pool_loss L H.pack
  rcases H with ⟨_, a,b,c,d,e,g⟩
  omega

theorem core_19_16 {L : List Neighbours} {h o t u n m f chi : Nat}
    (H : FaceData L h o t u m f) (euler : n + f = m + chi) :
    16 * m + 19 * chi ≤ 19 * n := by
  have s := mean_38_thirds H
  omega

theorem twelve_core {n m f chi : Nat} (h : 12 * f ≤ 2 * m) (euler : n + f = m + chi) :
    5 * m + 6 * chi ≤ 6 * n := by omega

theorem four_core {n m f chi : Nat} (h : 4 * f ≤ 2 * m) (euler : n + f = m + chi) :
    m + 2 * chi ≤ 2 * n := by omega

theorem six_core {n m f chi : Nat} (h : 6 * f ≤ 2 * m) (euler : n + f = m + chi) :
    2 * m + 3 * chi ≤ 3 * n := by omega

theorem leaf_lift {n m chi : Nat} (h : 16 * m + 19 * chi ≤ 19 * n) (k : Nat) :
    16 * (m + k) + 19 * chi + 3 * k ≤ 19 * (n + k) := by omega

theorem join_components {n m v e b : Nat}
    (a : 16 * m + min b (3 * n) ≤ 19 * n)
    (c : 16 * e + min b (3 * v) ≤ 19 * v) :
    16 * (m + e) + min b (3 * (n + v)) ≤ 19 * (n + v) := by omega

theorem global_bound {n m chi : Nat} (h : 16 * m + min (19 * chi) (3 * n) ≤ 19 * n)
    (size : 19 * chi ≤ 3 * n) : m ≤ 19 * (n - chi) / 16 := by omega

end ConwayThrackleFigureEightSystems
