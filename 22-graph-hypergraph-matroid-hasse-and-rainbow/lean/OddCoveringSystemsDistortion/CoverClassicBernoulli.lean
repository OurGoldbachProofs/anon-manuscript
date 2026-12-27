import Mathlib
import OddCoveringSystemsDistortion.CoverClassicBudget
import OddCoveringSystemsDistortion.CoverStage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 600000

namespace OddCoveringSystemsDistortion

/-- Nearest power of two to one fourth of the current prime, for the first block. -/
def sqThreshold (p : ℕ) : ℕ :=
  if p ≤ 6 then 1 else if p ≤ 12 then 2 else if p ≤ 24 then 4 else if p ≤ 48 then 8
  else if p ≤ 96 then 16 else if p ≤ 192 then 32 else if p ≤ 384 then 64 else 128

def sqDelta (p : ℕ) : ℚ :=
  if p ≤ 512 then sqThreshold p / (p : ℚ) else classicDelta p

def sqProb (p : ℕ) : ℚ := 1 / ((1 - sqDelta p) * p)

def sqBill (p k : ℕ) : ℚ := charge ((2 : ℚ)^k / p) (sqDelta p)

def sqStep (p : ℕ) (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  sqBill p k + (1 - sqProb p) * f k + sqProb p * f (k+1)

def sqPrice (endCost : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [] => endCost
  | p :: ps => sqStep p (sqPrice endCost ps)

def sqTail (k : ℕ) : ℚ := (4 : ℚ)^k * (2018653656 / 1000000000000)

def sqSeq : List ℕ := 3 :: ((List.range' 5 508).filter classicSieve)

theorem sqThreshold_bounds {p : ℕ} (hp : 3 ≤ p) : 0 < sqThreshold p ∧ 2 * sqThreshold p ≤ p := by
  unfold sqThreshold
  split_ifs <;> omega

theorem sqDelta_bounds {p : ℕ} (hp : 3 ≤ p) : 0 < sqDelta p ∧ sqDelta p ≤ 1 / 2 := by
  unfold sqDelta
  split
  · have hq : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    have ht : (0 : ℚ) < sqThreshold p := by exact_mod_cast (sqThreshold_bounds hp).1
    have he : 2 * (sqThreshold p : ℚ) ≤ p := by exact_mod_cast (sqThreshold_bounds hp).2
    exact ⟨div_pos ht hq, (div_le_iff₀ hq).mpr (by linarith)⟩
  exact classicDelta_bounds p

theorem sqProb_bounds {p : ℕ} (hp : 3 ≤ p) : 0 ≤ sqProb p ∧ sqProb p ≤ 1 := by
  have hq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have h : 1 ≤ (1 - sqDelta p) * p := by
    nlinarith only [(sqDelta_bounds hp).2, hq]
  exact ⟨one_div_nonneg.mpr (le_trans zero_le_one h), one_div_le_one_div_of_le
    zero_lt_one h |>.trans_eq one_div_one⟩

theorem sqBill_nonneg {p : ℕ} (hp : 3 ≤ p) (k : ℕ) : 0 ≤ sqBill p k :=
  div_nonneg (le_max_left _ _) (by linarith [(sqDelta_bounds hp).2])

theorem sqStep_mono {p : ℕ} (hp : 3 ≤ p) {f g : ℕ → ℚ}
    (h : ∀ k, f k ≤ g k) (k : ℕ) : sqStep p f k ≤ sqStep p g k := by
  obtain ⟨h₀,h₁⟩ := sqProb_bounds hp
  have : 0 ≤ 1 - sqProb p := sub_nonneg.mpr h₁
  unfold sqStep
  gcongr <;> apply h

theorem sqPrice_inc (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p) (k : ℕ) :
    sqPrice sqTail ps k ≤ sqPrice sqTail ps (k+1) := by
  induction ps generalizing k with
  | nil =>
    simp only [sqPrice, sqTail, pow_succ]
    linarith [(by positivity : 0 < (4 : ℚ)^k)]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hbill : sqBill p k ≤ sqBill p (k+1) := by
      have hd : 0 ≤ 1 - sqDelta p := by linarith [(sqDelta_bounds h).2]
      unfold sqBill charge
      gcongr
      · norm_num
      · omega
    obtain ⟨h₀,h₁⟩ := sqProb_bounds h
    exact add_le_add (add_le_add hbill (mul_le_mul_of_nonneg_left (ht k)
      (sub_nonneg.mpr h₁))) (mul_le_mul_of_nonneg_left (ht (k+1)) h₀)

theorem sqPrice_extend (p : ℕ) (ps : List ℕ) (hp : 3 ≤ p) (hs : ∀ q ∈ ps, 3 ≤ q)
    (k : ℕ) : sqPrice sqTail ps k ≤ sqPrice sqTail (p :: ps) k := by
  rw [sqPrice, sqStep]
  linarith [sqBill_nonneg hp k,
    mul_le_mul_of_nonneg_left (sqPrice_inc ps hs k) (sqProb_bounds hp).1]

theorem sqStep_tail {p : ℕ} (hp : 513 ≤ p) {m : ℚ} (hm : 0 ≤ m) (k : ℕ) :
    sqStep p (fun i => (4 : ℚ)^i * m) k ≤
      (4 : ℚ)^k * (classicLoss p + classicFactor p * m) := by
  have he : sqDelta p = classicDelta p := by simp [sqDelta, show ¬ p ≤ 512 from by omega]
  have hq : (513 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < p := by linarith
  have hq'' : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  obtain ⟨hd, hd'⟩ := classicDelta_bounds p
  have hu : 0 < 1 - classicDelta p := by linarith
  have hbill : sqBill p k ≤ (4 : ℚ)^k * classicLoss p := by
    unfold sqBill classicLoss
    rw [he]
    apply le_trans (charge_second hd hd' _)
    rw [div_pow, ← pow_mul, mul_comm k, pow_mul, show (2 : ℚ)^2 = 4 from by norm_num]
    calc
      _ ≤ 1 / (4 * classicDelta p * (1 - classicDelta p)) *
          ((4 : ℚ)^k / ((p : ℚ) - 1)^2) := by gcongr; linarith
      _ = _ := by field_simp
  have hf : 1 + 3 * sqProb p ≤ classicFactor p := by
    rw [sqProb, he, classicFactor]
    field_simp
    linarith
  unfold sqStep
  simp only [pow_succ]
  linarith only [hbill, mul_le_mul_of_nonneg_left hf (mul_nonneg
    (by positivity : 0 ≤ (4 : ℚ)^k) hm)]

theorem sqPrice_tail (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 513 ≤ p) (k : ℕ) :
    sqPrice (fun _ => 0) ps k ≤ sqTail k := by
  have haux (qs : List ℕ) (hq : ∀ q ∈ qs, Nat.Prime q ∧ 513 ≤ q) :
      0 ≤ classicCost qs ∧ ∀ i, sqPrice (fun _ => 0) qs i ≤ (4 : ℚ)^i * classicCost qs := by
    induction qs with
    | nil => simp [classicCost, sqPrice]
    | cons q qs ih =>
      obtain ⟨hc,ht⟩ := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
      have hb := (hq q (by simp)).2
      constructor
      · have hd := (classicDelta_bounds q).1
        have hd' : 0 ≤ 1 - classicDelta q := by linarith [(classicDelta_bounds q).2]
        exact add_nonneg (by unfold classicLoss; positivity)
          (mul_nonneg (classicFactor_nonneg (by omega)) hc)
      intro i
      exact le_trans (sqStep_mono (by omega : 3 ≤ q) ht i) (sqStep_tail hb hc i)
  exact (haux ps hp).2 k |>.trans (mul_le_mul_of_nonneg_left
    (classicCost_after_prefix ps hs hp) (by positivity))

theorem sqPrice_prefix_le (xs : List ℕ) (hsx : xs.Pairwise (· < ·))
    (hx : ∀ p ∈ xs, 3 ≤ p ∧ p ≤ 512)
    (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p ∈ xs ∨ 513 ≤ p)) (k : ℕ) :
    sqPrice (fun _ => 0) ps k ≤ sqPrice sqTail xs k := by
  induction xs generalizing ps k with
  | nil =>
    rw [sqPrice]
    exact sqPrice_tail ps hs (by simpa using hp) k
  | cons x xs ih =>
    obtain ⟨hxx, hxs⟩ := List.pairwise_cons.mp hsx
    obtain ⟨hlo,hhi⟩ := hx x (by simp)
    have hxt := fun q (hq : q ∈ xs) => hx q (List.mem_cons_of_mem _ hq)
    have hdrop (q : ℕ) (hq : q ∈ ps) (hn : q ≠ x) : Nat.Prime q ∧ (q ∈ xs ∨ 513 ≤ q) := by
      simpa [hn] using hp q hq
    by_cases hmiss : x ∈ ps
    · cases ps with
      | nil => simp at hmiss
      | cons p ps =>
        obtain ⟨hps,hss⟩ := List.pairwise_cons.mp hs
        have he : p = x := by
          by_contra hne
          have hlt := hps x ((List.mem_cons.mp hmiss).resolve_left (Ne.symm hne))
          rcases (hdrop p (by simp) hne).2 with hx' | hx'
          · exact (hxx p hx').asymm hlt
          · omega
        subst p
        exact sqStep_mono hlo (ih hxs hxt ps hss (fun q hq =>
          hdrop q (List.mem_cons_of_mem _ hq) (hps q hq).ne')) k
    · have hsub (q : ℕ) (hq : q ∈ ps) := hdrop q hq (by rintro rfl; exact hmiss hq)
      exact (ih hxs hxt ps hs hsub k).trans
        (sqPrice_extend x xs hlo (fun q hq => (hxt q hq).1) k)

theorem sqSeq_mem {p : ℕ} (hp : Nat.Prime p) (hl : 3 ≤ p) (hu : p ≤ 512) :
    p ∈ sqSeq := by
  by_cases h : p = 3
  · simp [sqSeq, h]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have h5 : 5 ≤ p := by omega
  exact List.mem_cons_of_mem _ <| List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨p-5, by omega, by omega⟩, classicSieve_prime hp h5⟩

theorem sqSeq_bounds {p : ℕ} (hp : p ∈ sqSeq) : 3 ≤ p ∧ p ≤ 512 := by
  rcases List.mem_cons.mp hp with rfl | h
  · decide
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp (List.mem_filter.mp h).1
  omega

theorem sqSeq_sorted : sqSeq.Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, List.Pairwise.filter _ (List.pairwise_lt_range' 1)⟩
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp (List.mem_filter.mp hq).1
  omega

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sqThreshold_bounds
#print axioms OddCoveringSystemsDistortion.sqDelta_bounds
#print axioms OddCoveringSystemsDistortion.sqProb_bounds
#print axioms OddCoveringSystemsDistortion.sqBill_nonneg
#print axioms OddCoveringSystemsDistortion.sqStep_mono
#print axioms OddCoveringSystemsDistortion.sqPrice_inc
#print axioms OddCoveringSystemsDistortion.sqPrice_extend
#print axioms OddCoveringSystemsDistortion.sqStep_tail
#print axioms OddCoveringSystemsDistortion.sqPrice_tail
#print axioms OddCoveringSystemsDistortion.sqPrice_prefix_le
#print axioms OddCoveringSystemsDistortion.sqSeq_mem
#print axioms OddCoveringSystemsDistortion.sqSeq_bounds
#print axioms OddCoveringSystemsDistortion.sqSeq_sorted
