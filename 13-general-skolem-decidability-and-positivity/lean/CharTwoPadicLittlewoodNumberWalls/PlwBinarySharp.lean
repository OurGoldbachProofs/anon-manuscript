module

public import CharTwoPadicLittlewoodNumberWalls.PlwBinary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw.Binary

/-- One extremal word, extended by zeros outside the tested prefix. -/
def extremal (i : ℕ) : ZMod 2 :=
  [0,1,1,0,1,0,1,1,1,0,1,1,1][i]?.getD 0

/-- A left inverse of the rectangular Hankel matrix excludes every recurrence. -/
theorem left_inverse {S : ℕ → ZMod 2} {d : ℕ}
    (A : Fin (d+1) → Fin (d+2) → ZMod 2)
    (h : ∀ j k : Fin (d+1),
      ∑ i : Fin (d+2), A j i * S (i.val+k.val) = if j = k then 1 else 0) :
    ¬ Bad S d 2 := by
  rintro ⟨q, hq, hz⟩
  apply hq
  funext j
  have hsum : ∑ i : Fin (d+2), A j i * coeff S q i.val = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hz i.val i.isLt, mul_zero]
  simp only [coeff, Finset.mul_sum, ← mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  change q j = 0
  simpa only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] using hsum

/-- Each natural number stores a row of an inverse in increasing bit order. -/
def row (A : List (List ℕ)) (s j i : ℕ) : ZMod 2 :=
  if (((A[s]?.getD [])[j]?.getD 0).testBit i) then 1 else 0

theorem check_rows (d : ℕ) (A : List (List ℕ)) (h : ∀ s : Fin (12-2*d), ∀ j k : Fin (d+1),
    ∑ i : Fin (d+2), row A s.val j.val i.val * extremal (s.val+(i.val+k.val)) =
      if j = k then 1 else 0) (s : ℕ) (hs : s + 2*d + 2 ≤ 13) :
    ¬ Bad (fun i => extremal (s+i)) d 2 :=
  left_inverse (fun j i => row A s j.val i.val) (h ⟨s, by omega⟩)

/-- The length thirteen witness attains the cutoff in the recurrence convention. -/
theorem sharp13 (s d : ℕ) (hs : s + 2*d + 2 ≤ 13) :
    ¬ Bad (fun i => extremal (s+i)) d 2 := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_rows 0 [[2],[1],[1],[2],[1],[2],[1],[1],[1],[2],[1],[1]] (by decide) s hs
  · exact check_rows 1 [[3,1],[2,3],[1,2],[2,1],[1,2],[3,1],[4,5],[2,3],[1,2],[3,1]]
      (by decide) s hs
  · exact check_rows 2 [[10,8,9],[5,4,7],[11,2,10],[7,1,5],[6,5,7],[3,7,6],[7,5,3],[11,10,9]]
      (by decide) s hs
  · exact check_rows 3 [[10,15,14,7],[5,14,7,10],[11,7,10,5],[17,23,5,22],[13,14,7,11],[14,7,11,13]]
      (by decide) s hs
  · exact check_rows 4 [[44,41,14,7,38],[22,29,7,10,19],[11,17,28,5,22],[17,28,14,22,11]]
      (by decide) s hs
  · exact check_rows 5 [[63,41,29,7,53,19],[41,34,56,53,44,63]] (by decide) s hs


/-- A two-by-two square beginning in row d at column x+d reads input from
x−1 through x+2d+2 inclusive. Here N counts all letters, including both margins. -/
def Visible (S : ℤ → ZMod 2) (N : ℕ) : Prop :=
  ∃ (x : ℤ) (d : ℕ), 1 ≤ x ∧ x + 2*d + 2 < (N : ℤ) ∧ Square S x d 2

theorem visible_iff (S : ℤ → ZMod 2) (N : ℕ) :
    Visible S (N+2) ↔ ∃ s d : ℕ, s + 2*d + 2 ≤ N ∧
      Bad (fun i => S ((s : ℤ) + 1 + i)) d 2 := by
  constructor
  · rintro ⟨x, d, hx, hn, hs⟩
    obtain ⟨k,hk,hb⟩ := gap_to_bad (by decide) (square_gap hs)
    refine ⟨(x-1).toNat, k, by omega, ?_⟩
    rw [show (((x-1).toNat : ℕ) : ℤ) + 1 = x by omega]
    exact hb
  rintro ⟨s, d, hn, hb⟩
  exact ⟨(s : ℤ) + 1, d, by omega, by omega, bad_square hb⟩

theorem forced16 (S : ℤ → ZMod 2) : Visible S 16 := by
  apply (visible_iff S 14).mpr
  obtain ⟨s,d,hs,hb⟩ := forced14 (fun n => S ((n : ℤ)+1))
  refine ⟨s, d, hs, ?_⟩
  have he : (fun i : ℕ => S ((s : ℤ)+1+i)) = fun i : ℕ => S (((s+i : ℕ) : ℤ)+1) := by
    funext i
    congr 1
    omega
  rw [he]
  exact hb

theorem sharp15 : ¬ Visible (fun z => extremal (z-1).toNat) 15 := by
  intro h
  obtain ⟨s,d,hs,hb⟩ := (visible_iff _ 13).mp h
  apply sharp13 s d hs
  have he : (fun i : ℕ => extremal ((s : ℤ)+1+i-1).toNat) = fun i => extremal (s+i) := by
    funext i
    congr 1
    omega
  rw [← he]
  exact hb

end Plw.Binary
