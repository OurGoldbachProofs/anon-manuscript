import LogRankSignedRectangleAndTensorSystems.LrsSCounting
import LogRankSignedRectangleAndTensorSystems.LrsSSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {S : Finset Y}

theorem slice_sum (M : Matrix X Y ℝ) (a : Y → Finset Y) (ha : ∀ y, a y ⊆ S)
    (x : X) (y : Y) :
    ∑ i : ↥S, M x i.val * bit {v | i.val ∈ a v} y = ∑ i ∈ a y, M x i := by
  classical
  rw [← Finset.sum_subtype S (fun i => Iff.rfl :
    ∀ i, i ∈ S ↔ i ∈ S) (fun i => M x i * bit {v | i ∈ a v} y)]
  have e : S.filter (fun i => i ∈ a y) = a y := by
    ext i
    simp only [Finset.mem_filter, and_iff_right_of_imp (show i ∈ a y → i ∈ S from fun hi => ha y hi)]
  calc
    _ = ∑ i ∈ S with i ∈ a y, M x i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ a y
      · rw [bit_of_mem (show y ∈ {v | i ∈ a v} from hi), ite_eq_left hi, mul_one]
      · rw [bit_of_notMem (show y ∉ {v | i ∈ a v} from hi), ite_eq_right hi, mul_zero]
    _ = _ := by rw [e]

theorem spanning_signed (h : Binary M) (hs : SpansByDifferences M S) :
    HasSignedTiles M (S.card + S.card) := by
  choose A B hA hB e using hs
  let R := fun i : ↥S => {x | M x i.val = 1}
  let P := fun a : Y → Finset Y => fun i : ↥S => {v | i.val ∈ a v}
  let W := fun a : Y → Finset Y => ∑ i : ↥S, tile (R i) (P a i)
  have hw (a : Y → Finset Y) : HasSumTiles (W a) S.card := by
    simpa only [Fintype.card_coe] using sumTiles_of_family R (P a) (M := W a) rfl
  have eq : M = W A - W B := by
    ext x y
    simp only [W, R, P, Matrix.sub_apply, Matrix.sum_apply, tile_apply, bit_of_binary h]
    rw [slice_sum M A hA, slice_sum M B hB]
    exact e y x
  rw [eq]
  exact sub_signedTiles (hw A) (hw B)

-- Explicit version of the signed rectangle bound of
-- Hambardzumyan, Lovett and Shirley.
def hlsCost (r : ℕ) : ℕ := 2 * ((2 * Nat.clog 2 r + 2) * r)

theorem hls_signed_bound [Fintype X] [Fintype Y] (h : Binary M) :
    srr M ≤ hlsCost M.rank := by
  obtain ⟨S,hs,hg⟩ := exists_distinct_spanning M
  apply (srr_le (spanning_signed h hg)).trans
  rw [hlsCost, two_mul]
  exact Nat.add_le_add (distinct_size h hs) (distinct_size h hs)

theorem hlsCost_mono : Monotone hlsCost := by
  intro x y h
  unfold hlsCost
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 h)) _) h)

theorem hlsCost_poly (r : ℕ) : hlsCost r ≤ 4 * (r + 1) ^ 2 := by
  have hr : Nat.clog 2 r ≤ r := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  unfold hlsCost
  nlinarith only [Nat.mul_le_mul_right r hr]

end LogRankSignedRectangleAndTensorSystems
