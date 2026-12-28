import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

structure LongFace where
  d : Nat
  h : Nat
  o : Nat
  t : Nat
  a : Nat
  b : Nat
  c : Nat

structure EightPacking (F : LongFace) : Prop where
  long : 14 ≤ F.d
  even : F.d % 2 = 0
  size : F.h + F.o + F.t ≤ F.d
  six : F.h ≤ 6*F.a
  eight : F.o ≤ 8*F.b
  ten : F.t ≤ 10*F.c
  small : F.d < 18 → F.h = 0
  smaller : F.d < 16 → F.o = 0
  at14 : F.d = 14 → F.t ≤ 4*F.c
  at16 : F.d = 16 → F.o ≤ 3*F.b
  at18 : F.d = 18 → F.h ≤ 3*F.a
  at20 : F.d = 20 → F.h ≤ 5*F.a
  gaps : 2 ≤ F.a+F.b+F.c → F.h + F.o + F.t + 6*F.a + 4*F.b + 2*F.c ≤ F.d
  twoHex : F.a = 2 → F.b + F.c = 0 → F.h + 14 ≤ F.d

set_option maxHeartbeats 2000000 in
theorem eight_local (F : LongFace) (h : EightPacking F) :
    480 + 40*F.h + 20*F.o + 8*F.t ≤ 39*F.d := by
  rcases h with ⟨l,e,s,a,b,c,x,y,z,u,v,w,g,p⟩
  by_cases d : F.d = 14
  · specialize x (by omega)
    specialize y (by omega)
    specialize z d
    by_cases f : F.c ≤ 2 <;> omega
  by_cases d' : F.d = 16
  · specialize x (by omega)
    specialize u d'
    by_cases f : F.b ≤ 1 <;> by_cases j : F.c = 0 <;> omega
  by_cases k : 2 ≤ F.a+F.b+F.c
  · specialize g k
    by_cases h2 : 2 ≤ F.a
    · by_cases e2 : F.a = 2
      · specialize p e2
        by_cases none : F.b+F.c = 0 <;> omega
      · omega
    by_cases h0 : F.a = 0
    · by_cases k0 : F.b ≤ 1 <;> omega
    by_cases h18 : F.d = 18
    · specialize v h18
      by_cases k0 : F.b = 0 <;> omega
    by_cases h20 : F.d = 20
    · specialize w h20
      by_cases k0 : F.b = 0 <;> omega
    by_cases k0 : F.b = 0 <;> omega
  · by_cases h18 : F.d = 18
    · specialize v h18
      omega
    omega

def faceSum (p : LongFace → Nat) (L : List LongFace) : Nat := (L.map p).sum

theorem eight_total (L : List LongFace) (h : ∀ F ∈ L, EightPacking F) :
    480*L.length + 40*faceSum LongFace.h L + 20*faceSum LongFace.o L +
    8*faceSum LongFace.t L ≤ 39*faceSum LongFace.d L := by
  induction L with
  | nil => simp [faceSum]
  | cons F L ih =>
    have hh := eight_local F (h F (List.mem_cons_self ..))
    specialize ih (fun G hg => h G (List.mem_cons_of_mem _ hg))
    simp only [faceSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem branch_budget {n m f chi b k : Nat}
    (euler : n + f = m + chi) (hand : k + 2*n = 2*m + 2*b)
    (deg : 3*b ≤ k) : k + 6*chi ≤ 6*f := by omega

structure EightLedger (L : List LongFace) (h o t u m n f chi : Nat) : Prop where
  packing : ∀ F ∈ L, EightPacking F
  totalH : faceSum LongFace.h L = 6*h
  totalO : faceSum LongFace.o L = 8*o
  totalT : faceSum LongFace.t L = 10*t
  faceCount : f = L.length + h + o + t + u
  allSides : 2*m = faceSum LongFace.d L + 6*h + 8*o + 10*t + 12*u
  euler : n+f = m+chi
  branches : ∃ b k j, k + 2*n = 2*m + 2*b ∧ 3*b ≤ k ∧ j ≤ k ∧
    12*u + 6*h + 8*o + 10*t ≤ faceSum LongFace.d L + j

theorem eight_density {L : List LongFace} {h o t u m n f chi : Nat}
    (e : EightLedger L h o t u m n f chi) :
    477*f + 3*chi ≤ 79*m ∧ 398*m + 480*chi ≤ 477*n := by
  have sum := eight_total L e.packing
  rcases e with ⟨_,hh,ho,ht,fc,sc,ec,b,k,j,hk,hb,hj,w⟩
  have := branch_budget ec hk hb
  omega

theorem strictly_below : 5 * 477 < 6 * 398 := by decide

theorem pair_list {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 6) :
    r+(12-r)+(12-r) ≤ 22 ∧ 2 ≤ 12-r := by omega

end ConwayThrackleFigureEightSystems
