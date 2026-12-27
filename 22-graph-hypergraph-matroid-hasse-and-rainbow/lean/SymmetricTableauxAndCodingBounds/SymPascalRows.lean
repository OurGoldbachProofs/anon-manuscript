module

public import SymmetricTableauxAndCodingBounds.SymTrudi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Lattice

open Finset

open scoped Classical

variable {n r : ℕ}

/-- The n dividers of a weak row of length r on n + 1 letters. -/
def dividers (p : Line (n + 1) r) (i : Fin n) : ℕ :=
  (p i.castSucc.succ).val + i.val

lemma dividers_mono {p : Line (n + 1) r} (hp : good false 0 r p) :
    StrictMono (dividers p) := by
  have h : Monotone (fun i => (p i).val) :=
    Fin.monotone_iff_le_succ.mpr fun i => (hp.2.2 i).1
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (h (show i.castSucc.succ ≤ j.castSucc.succ from Nat.succ_le_succ hij.le)) hij

lemma dividers_mem {p : Line (n + 1) r} (hp : good false 0 r p) :
    univ.image (dividers p) ∈ powersetCard n (range (r+n)) := by
  rw [mem_powersetCard, card_image_of_injective _ (dividers_mono hp).injective,
    card_univ, Fintype.card_fin]
  refine ⟨image_subset_iff.mpr fun i _ => mem_range.mpr ?_,rfl⟩
  unfold dividers
  omega

lemma dividers_injective {p q : Line (n + 1) r} (hp : good false 0 r p)
    (hq : good false 0 r q) (he : univ.image (dividers p) = univ.image (dividers q)) :
    p = q := by
  have hd := (mem_powersetCard.mp (dividers_mem hp)).2
  have same : dividers p = dividers q := by
    exact (orderEmbOfFin_unique hd (fun i => mem_image_of_mem _ (mem_univ i))
      (dividers_mono hp)).trans (orderEmbOfFin_unique hd
        (fun i => by rw [he]; exact mem_image_of_mem _ (mem_univ i)) (dividers_mono hq)).symm
  funext i
  apply Fin.ext
  cases i using Fin.cases with
  | zero => rw [hp.1, hq.1]
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, hp.2.1, hq.2.1]
    | cast j => exact Nat.add_right_cancel (congrFun same j)

lemma dividers_bounds {f : Fin n → ℕ} (hf : StrictMono f) (hb : ∀ i, f i < r + n)
    (i : Fin n) : i.val ≤ f i ∧ f i ≤ r + i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    constructor
    · induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hl := hf (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
    · induction i using Fin.reverseInduction with
      | last =>
        have := hb (Fin.last m)
        simp only [Fin.val_last]
        omega
      | cast j ih =>
        have hl := hf (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega

def dividerLine (r : ℕ) (f : Fin n → ℕ) : Line (n + 1) r :=
  Fin.cases 0 (Fin.lastCases (Fin.last r)
    (fun i : Fin n => ⟨min r (f i - i.val), Nat.lt_succ_of_le (min_le_left _ _)⟩))

lemma dividerLine_good {f : Fin n → ℕ} (hf : StrictMono f) :
    good false 0 r (dividerLine r f) := by
  refine ⟨by simp [dividerLine], ?_, fun i => ⟨?_, by simp⟩⟩
  · rw [← Fin.succ_last]
    simp only [dividerLine, Fin.cases_succ, Fin.lastCases_last, Fin.val_last]
  · cases i using Fin.cases with
    | zero => simp [dividerLine]
    | succ i =>
      rw [Fin.castSucc_succ]
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        cases i using Fin.lastCases with
        | last =>
          simp only [dividerLine, Fin.cases_succ, Fin.lastCases_castSucc]
          rw [Fin.succ_last, Fin.lastCases_last, Fin.val_last]
          exact min_le_left _ _
        | cast j =>
          have hl := hf (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
          simp only [dividerLine, Fin.cases_succ, Fin.lastCases_castSucc]
          rw [Fin.succ_castSucc j, Fin.lastCases_castSucc]
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega

lemma dividers_dividerLine {f : Fin n → ℕ} (hf : StrictMono f)
    (hb : ∀ i, f i < r + n) : dividers (dividerLine r f) = f := by
  funext i
  have := dividers_bounds hf hb i
  simp only [dividers, dividerLine, Fin.cases_succ, Fin.lastCases_castSucc]
  omega

theorem weak_row_count (r n : ℕ) :
    (univ.filter fun p : Line (n+1) r => good false 0 r p).card = (r+n).choose n := by
  rw [← card_range (r+n), ← card_powersetCard]
  refine card_bij (fun p _ => univ.image (dividers p))
    (fun _ hp => dividers_mem (mem_filter.mp hp).2)
    (fun _ hp _ hq => dividers_injective (mem_filter.mp hp).2 (mem_filter.mp hq).2) ?_
  intro s hs
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
  refine ⟨dividerLine r (s.orderEmbOfFin hc),
    mem_filter.mpr ⟨mem_univ _, dividerLine_good (s.orderEmbOfFin hc).strictMono⟩, ?_⟩
  have hb (i) : s.orderEmbOfFin hc i < r+n := mem_range.mp (hsub (s.orderEmbOfFin_mem hc i))
  rw [dividers_dividerLine (s.orderEmbOfFin hc).strictMono hb, image_orderEmbOfFin_univ]

lemma complete_one (r n : ℕ) :
    complete (fun _ : Fin (n+1) => (1 : ℚ)) r = ((r+n).choose n : ℚ) := by
  unfold complete row
  rw [ite_eq_right (by omega), Int.toNat_natCast, ← weak_row_count]
  simp only [weigh, mon, one_pow, prod_const_one, sum_boole]

lemma complete_pascal (lam : Fin (n+1) → ℕ) (i j : Fin (n+1)) :
    complete (fun _ : Fin (n+1) => (1 : ℚ)) ((lam i : ℤ) - i.val + j.val) =
      ((target lam i + j.val).choose n : ℚ) := by
  rw [← index_entry]
  by_cases h : target lam i < offset j
  · rw [complete, row_negative _ _ (by omega),
      Nat.choose_eq_zero_of_lt (by unfold offset at h; omega), Nat.cast_zero]
  · rw [← Nat.cast_sub (le_of_not_gt h), complete_one]
    congr 2
    unfold offset at *
    omega

end SymmetricTableauxAndCodingBounds.Lattice
