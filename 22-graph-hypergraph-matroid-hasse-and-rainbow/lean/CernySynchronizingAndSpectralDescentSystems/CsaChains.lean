import CernySynchronizingAndSpectralDescentSystems.CsaArea

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem line_0 : validRow 490000000 540400000 4000000 773 9020 219504292
    1150149 220000 510000000 506000000 50991416 5300400000 := by
  unfold validRow
  decide +kernel

theorem line_1 : validRow 540400000 585000000 5000000 513 18040 242975432
    1661796 220000 459600000 454600000 54449136 5576400000 := by
  unfold validRow
  decide +kernel

theorem line_2 : validRow 585000000 622800000 6000000 349 36080 262504173
    2537302 220000 415000000 409000000 59991654 5795800000 := by
  unfold validRow
  decide +kernel

theorem line_3 : validRow 622800000 652900000 8000000 219 72160 278514232
    3375776 220000 377200000 369200000 65771536 5969200000 := by
  unfold validRow
  decide +kernel

theorem line_4 : validRow 652900000 669100000 10000000 145 144320 280555127
    4862492 220000 347100000 337100000 91789746 5989500000 := by
  unfold validRow
  decide +kernel

theorem line_5 : validRow 501000000 550600000 5000000 559 17660 226213886
    1773726 150000 499000000 494000000 48572228 5380600000 := by
  unfold validRow
  decide +kernel

theorem line_6 : validRow 550600000 593300000 6000000 381 35320 248001856
    2647002 150000 449400000 443400000 54596288 5633400000 := by
  unfold validRow
  decide +kernel

theorem line_7 : validRow 593300000 628000000 8000000 237 70640 266253762
    3596046 150000 406700000 398700000 60792476 5836300000 := by
  unfold validRow
  decide +kernel

theorem line_8 : validRow 628000000 653600000 11000000 145 141280 279810205
    4648633 150000 372000000 361000000 68379590 5981600000 := by
  unfold validRow
  decide +kernel

theorem line_9 : validRow 653600000 668800000 15000000 89 282560 287316765
    6446052 150000 346400000 331400000 78966470 6058400000 := by
  unfold validRow
  decide +kernel

theorem low_chain (D : ℕ → K) (t X : K)
    (step : ∀ i : ℕ, i < 5 → areaStep (D i) (D (i+1)) (2^i*t) X)
    (start : 490000000 ≤ D 0) (time : t ≤ 9020) (finish : D 5 ≤ 668000000) :
    8*220000*(billion : K) < X := by
  by_contra! cost
  norm_num at cost
  have h0 := row_implication _ _ _ _ line_0 (step 0 (by decide))
    (by norm_num; linarith only [time]) (by norm_num; exact start) (by norm_num; exact cost)
  have h1 := row_implication _ _ _ _ line_1 (step 1 (by decide))
    (by norm_num; linarith only [time]) h0.le (by norm_num; exact cost)
  have h2 := row_implication _ _ _ _ line_2 (step 2 (by decide))
    (by norm_num; linarith only [time]) h1.le (by norm_num; exact cost)
  have h3 := row_implication _ _ _ _ line_3 (step 3 (by decide))
    (by norm_num; linarith only [time]) h2.le (by norm_num; exact cost)
  have h4 := row_implication _ _ _ _ line_4 (step 4 (by decide))
    (by norm_num; linarith only [time]) h3.le (by norm_num; exact cost)
  norm_num at h4
  linarith only [finish,h4]

theorem high_chain (D : ℕ → K) (t X : K)
    (step : ∀ i : ℕ, i < 5 → areaStep (D i) (D (i+1)) (2^i*t) X)
    (start : 501000000 ≤ D 0) (time : t ≤ 17660) (finish : D 5 ≤ 668000000) :
    8*150000*(billion : K) < X := by
  by_contra! cost
  norm_num at cost
  have h0 := row_implication _ _ _ _ line_5 (step 0 (by decide))
    (by norm_num; linarith only [time]) (by norm_num; exact start) (by norm_num; exact cost)
  have h1 := row_implication _ _ _ _ line_6 (step 1 (by decide))
    (by norm_num; linarith only [time]) h0.le (by norm_num; exact cost)
  have h2 := row_implication _ _ _ _ line_7 (step 2 (by decide))
    (by norm_num; linarith only [time]) h1.le (by norm_num; exact cost)
  have h3 := row_implication _ _ _ _ line_8 (step 3 (by decide))
    (by norm_num; linarith only [time]) h2.le (by norm_num; exact cost)
  have h4 := row_implication _ _ _ _ line_9 (step 4 (by decide))
    (by norm_num; linarith only [time]) h3.le (by norm_num; exact cost)
  norm_num at h4
  linarith only [finish,h4]

theorem doubling_bound (D : ℕ → K) (t c β E : K)
    (hc : 0 ≤ c) (he : E ≤ 13/1000*c) (finish : D 5 ≤ 668000000)
    (start : (490000000 ≤ D 0 ∧ t ≤ 9020) ∨
      (15/10000 ≤ c ∧ 501000000 ≤ D 0 ∧ t ≤ 17660))
    (step : ∀ i : ℕ, i < 5 → areaStep (D i) (D (i+1)) (2^i*t)
      (8*(billion : K)^2*(1/9-c*(1+c)/18+E-β))) : β < 1109/10000 := by
  rcases start with ⟨h,t0⟩|⟨c0,h,t0⟩
  · have save := low_chain D t _ step h t0 finish
    unfold billion at save
    linarith only [hc,he,save,sq_nonneg c]
  · have save := high_chain D t _ step h t0 finish
    unfold billion at save
    linarith only [c0,he,save,sq_nonneg c]

end CernySynchronizingAndSpectralDescentSystems
