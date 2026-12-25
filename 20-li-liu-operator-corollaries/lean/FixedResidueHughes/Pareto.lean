import FixedResidueHughes.Exponents

namespace FixedResidueHughes

def tent (P t : ℚ) := max 0 (min (t/2) (2*P-t))

theorem boundaryAnchors (P : ℚ) (h : 0 ≤ P) :
    tent P 0 = 0 ∧ tent P (2*P) = 0 := by
  simp [tent,h]

theorem boundarySlope (P s t : ℚ) (h : s ≤ t) :
    tent P s - (t-s) ≤ tent P t ∧ tent P t ≤ tent P s+(t-s)/2 := by
  unfold tent
  have f (u : ℚ) : min (u/2) (2*P-u) ≤ max 0 (min (u/2) (2*P-u)) := le_max_right _ _
  have g (u : ℚ) : 0 ≤ max 0 (min (u/2) (2*P-u)) := le_max_left _ _
  have fs := f s
  have ft := f t
  have gs := g s
  have gt := g t
  constructor
  · rw [sub_le_iff_le_add]
    apply max_le
    · linarith
    rcases le_total (t/2) (2*P-t) with h'|h'
    · rw [min_eq_left h'] at ft ⊢
      linarith [min_le_left (s/2) (2*P-s)]
    · rw [min_eq_right h'] at ft ⊢
      linarith [min_le_right (s/2) (2*P-s)]
  · apply max_le
    · linarith
    rcases le_total (s/2) (2*P-s) with h'|h'
    · rw [min_eq_left h'] at fs ⊢
      linarith [min_le_left (t/2) (2*P-t)]
    · rw [min_eq_right h'] at fs ⊢
      linarith [min_le_right (t/2) (2*P-t)]

theorem negativeTail (P m y u ε b : ℚ) (hp : 0 ≤ u) (hm : 0 ≤ m) (hy : P ≤ y)
    (hu : m+y-2*P ≤ -u) (he : 0 ≤ ε) (hb : 0 ≤ b) :
    ε*(m+y-2*P)-b*tent P y ≤ -(ε+b/2)*u := by
  have ht : u/2 ≤ tent P y := by
    exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hu he,mul_le_mul_of_nonneg_left ht hb]

theorem shortWindow (U m d : ℚ) (hu : 0 < U) (hm : 0 ≤ m) (hl : m ≤ U/16)
    (hd : -(U/16) ≤ d) (hf : d ≤ U/16) : |(m-d)/2| < U/8 := by
  rw [abs_lt]
  constructor <;> linarith

theorem paretoPoint (U ℓ : ℚ) (hu : 0 < U) (hl : 1 ≤ ℓ) :
    let ε := 1/(4*ℓ)
    ε*(U/16) = U/(64*ℓ) ∧
    U/256 ≤ (ε+(1/8)/2)*(U/16) ∧ 1/4 ≤ 1/2-ε ∧ 0 < ε := by
  dsimp only
  have hl' : 0 < ℓ := by linarith
  have hp : (0 : ℚ) < 1/(4*ℓ) := by positivity
  refine ⟨by field_simp; norm_num,?_,?_,hp⟩
  · linarith only [mul_pos hp hu]
  · have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4)
      (show (4:ℚ) ≤ 4*ℓ by linarith)
    linarith

theorem centralBudget (V m d ε : ℚ) (hv : 0 < V) (hm : 16*V ≤ m)
    (hd : d ≤ V) (he : 0 ≤ ε) (he' : ε ≤ 1/4) :
    ε*d-m/8 ≤ -7*V/4 := by
  linarith only [hm,mul_le_mul_of_nonneg_left hd he,mul_le_mul_of_nonneg_right he' hv.le]

theorem simultaneousBudget (A B C : ℚ) (ha : 0 < A)
    (hb : B ≤ A/4) (hc : C ≤ A/4) : B+2*C-2*A ≤ -A ∧ B+C-A ≤ -A/2 := by
  constructor <;> linarith

theorem originalBarrier (u U ℓ : ℚ) (hl : 1 ≤ ℓ) (h : u ≤ U) :
    1/(4*ℓ)*u ≤ U/(4*ℓ) := by
  have hp : 0 < ℓ := by linarith
  field_simp
  exact h

end FixedResidueHughes
