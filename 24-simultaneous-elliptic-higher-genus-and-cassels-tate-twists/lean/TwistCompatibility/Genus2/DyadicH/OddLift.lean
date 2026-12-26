import TwistCompatibility.Genus2.DyadicH.OddDepth

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk
open Elliptic.DyadicPadic
open PadicGeneral (centered Separated)
local notation "R" => ZMod 8
local notation "𝔽" => ZMod 2
variable {x d : ℚ_[2]} {n k m : ℕ} {u : ℤ_[2]}

/-- Remove an even number of levels only after all the mod-eight digits
in the two factor differences have stabilized. -/
def Fits (k n : ℕ) := n = 0 ∨ 7 ≤ k

theorem compress (hk : 2 ≤ k) :
    ∃ (t : Fin 7) (n : ℕ), k = t.val+2+2*n ∧ Fits (t.val+2) n := by
  by_cases hl : k ≤ 8
  · exact ⟨⟨k-2,by omega⟩,0,by simp; omega,Or.inl rfl⟩
  refine ⟨⟨5 + (k-7)%2,by omega⟩,(k-7)/2,?_,Or.inr ?_⟩ <;> simp; omega

theorem tail_pow (hn : n = 0 ∨ 3 ≤ k) : (2:R)^(k+2*n) = 2^k := by
  rcases hn with rfl|hk
  · simp
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add,show (2:R)^3 = 0 by decide,zero_mul,zero_mul]

theorem tail_sub (hk : 2 ≤ k) (hn : n = 0 ∨ 4 ≤ k) :
    (2:R)^(k+2*n-1) = 2^(k-1) := by
  rw [show k+2*n-1 = k-1+2*n by omega,tail_pow (by omega : n = 0 ∨ 3 ≤ k-1)]

theorem tail_digit (k n : ℕ) (a : R) : digit (k+2*n) a = digit k a := by
  simp [digit,show (2:𝔽) = 0 by decide]

theorem roots_tail (hk : 2 ≤ k) (hn : Fits k n) (u : R) (D : Cl2) :
    roots (k+2*n) u D = roots k u D := by
  unfold Fits at hn
  rw [roots,roots,tail_sub hk (by omega : n = 0 ∨ 4 ≤ k),
    tail_pow (by omega : n = 0 ∨ 3 ≤ k),tail_digit]

theorem raw_tail (hk : 2 ≤ k) (hm : 2 ≤ m) (hn : Fits k n)
    (ht : 7 ≤ k → 4 ≤ m) (u w : R) :
    raw (k+2*n) (m+2*n) u w = raw k m u w := by
  unfold Fits at hn
  rw [raw,raw,tail_sub hk (by omega : n = 0 ∨ 4 ≤ k),
    tail_sub hm (by omega : n = 0 ∨ 4 ≤ m),tail_pow (by omega : n = 0 ∨ 3 ≤ m),
    show min (m+2*n) (k+2*n) = min m k + 2*n by omega,
    Nat.add_sub_add_right,Nat.add_sub_add_right,tail_digit,tail_digit]

theorem roots_mem (hk : 2 ≤ k) (hn : Fits k n) (hu : (red u).val%2 = 1)
    (s : Separated (shift (k+2*n) u)) (d : ℚ_[2]) (i : Fin 4) :
    roots k (red u) (cl2 d) i ∈ image (centered (shift (k+2*n) u)) d := by
  have h := torsion_factors s d i
  have he : cl2 (shift (k+2*n) u-1) = digit (k+2*n) (red u) :=
    scaled _ (by rw [shift,add_sub_cancel_left]) hu
  rw [he,double_shift (by omega : 2 ≤ k+2*n),shifted (by omega : 0 < k+2*n)] at h
  rw [← roots_tail hk hn]
  exact Submodule.subset_span (rows_iff.mpr ⟨_,h⟩)

theorem centered_rev (h : ℚ_[2]) (i : Fin 5) :
    centered h i.rev = -centered h i := by
  fin_cases i <;> simp [centered,Fin.rev]

theorem local_factor (k m : ℕ) (u : ℤ_[2]) (w : R) (d : ℚ_[2]) (b : Bool)
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hu : (red u).val%2 = 1)
    (hw : w.val%2 = 1) (hne : m ≠ k) (hz : trace (localRow k m (red u) w (cl2 d) b) = 0) :
    localRow k m (red u) w (cl2 d) b ∈ image (centered (shift k u)) d := by
  let v : ℤ_[2] := w.val
  have hv : red v = w := by unfold v; rw [map_natCast,ZMod.natCast_zmod_val]
  have hh := raw_value hk hm hu (by rw [hv]; exact hw : (red v).val%2 = 1) hne
  rw [hv] at hh
  let x := shift m v
  let h := shift k u
  refine Submodule.subset_span (rows_iff.mpr ⟨if b then -x else x,
    (trace_eq _).symm.trans hz,?_⟩)
  intro i hi
  cases b
  · exact congrArg (cl2 d + ·) (hh i)
  change cl2 d + negClass + raw k m (red u) w i.rev = cl2 d + cl2 (-x-centered h i)
  have ha : x - centered h i.rev ≠ 0 := by
    rw [centered_rev]
    exact sub_ne_zero.mpr (fun he => hi (show -x = centered h i by rw [he,neg_neg]))
  rw [hh,show -x-centered h i = -(x - centered h i.rev) by rw [centered_rev]; ring,
    cl_neg ha,add_assoc]
  rfl

theorem local_member (hk : 2 ≤ k) (hm : 2 ≤ m) (hn : Fits k n)
    (ht : 7 ≤ k → 4 ≤ m) (hu : (red u).val%2 = 1) {w : R}
    (hw : w.val%2 = 1) (hne : m ≠ k) (b : Bool)
    (hz : trace (localRow k m (red u) w (cl2 d) b) = 0) :
    localRow k m (red u) w (cl2 d) b ∈ image (centered (shift (k+2*n) u)) d := by
  have he : localRow (k+2*n) (m+2*n) (red u) w (cl2 d) b =
      localRow k m (red u) w (cl2 d) b := by
    unfold localRow
    rw [raw_tail hk hm hn ht]
  rw [← he]
  exact local_factor _ _ u w d b (by omega) (by omega) hu hw (by omega) (by rw [he,hz])

end TwistCompatibility.Genus2.DyadicH.OddDisk
