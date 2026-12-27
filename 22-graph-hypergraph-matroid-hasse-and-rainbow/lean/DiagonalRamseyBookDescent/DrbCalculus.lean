import Mathlib
import DiagonalRamseyBookDescent.DrbRetain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

inductive BookGoal where
  | host (k l : ℕ) (q N : ℝ)
  | rows (k l t : ℕ) (p A B : ℝ)

def bookMeaning : BookGoal → Prop
  | .host k l q N => ∀ g : SmallColor, smallSym g → ∀ X : Finset ℕ,
      N ≤ X.card → q*(X.card:ℝ)^2 ≤ redCount g X → smallGood g X (k+1) (l+1)
  | .rows k l t p A B => ∀ g : SmallColor, smallSym g → ∀ X Y : Finset ℕ,
      A ≤ X.card → B ≤ Y.card → rowFloor g X Y p → ¬avoiding g X Y k l t

/-- Every field of a certificate is arithmetic or an earlier derivation. -/
inductive BookProof : BookGoal → Prop
  | pascal {k l : ℕ} {q N : ℝ} (ok : ((k+l).choose k:ℝ) ≤ N) :
      BookProof (.host k l q N)
  | trim {k l : ℕ} {q N p A B : ℝ} (prev : BookProof (.rows k l l p A B))
      (hp : 0 ≤ p) (hq : p < q) (hn : 0 < N) (ha : A ≤ (q-p)*N) (hb : B ≤ N) :
      BookProof (.host k l q N)
  | blue {k l t : ℕ} {q N p A B H : ℝ}
      (call : BookProof (.host k (t+1) q N)) (prev : BookProof (.rows k l t p H B))
      (hq : q < 1) (hn : N ≤ A) (hh : H ≤ (1-q)*A-1) :
      BookProof (.rows k l (t+1) p A B)
  | stop {k l t n m e : ℕ} {p L M a h s c d x y D b δ A B : ℝ}
      (src : LineProof x y D) (hD : 0 < D) (hc : ticket n m e p L M a h s c d)
      (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
      (hr : 100000+x^(e+1) ≤ L*100000*x^(e+1)) (hw : 1 ≤ M*b)
      (hd : 0 < δ) (ha : 0 < A) (hB : 0 < B)
      (cost : 100000*D^(e+1)*(x^(e+1))^k*(y^(e+1))^l*b^t < δ^(m+1)*A*B^(e+1)) :
      BookProof (.rows k l t (p+δ) A B)

theorem soundBook {goal : BookGoal} (pr : BookProof goal) : bookMeaning goal := by
  induction pr with
  | pascal ok =>
    intro g hg X h _
    exact smallClassical _ _ g hg X (by exact_mod_cast ok.trans h)
  | @trim k l q N p A B _ hp hq hn ha hb ih =>
    intro g hg X hx he
    by_contra bad
    have hp0 := hn.trans_le hx
    obtain ⟨T,ht,hr,hs⟩ := trimRows g X hp (by exact_mod_cast hp0) he
    have ht0 := ha.trans ((mul_le_mul_of_nonneg_left hx (sub_pos.mpr hq).le).trans hs)
    apply ih g hg T X ht0 (hb.trans hx) hr
    have h0 := avoidInitial bad
    unfold avoiding
    rw [show T ∪ X = X by exact Finset.union_eq_right.mpr ht]
    exact ⟨fun r => bad (.inl r),h0.2.1,fun z => h0.2.2 (smallIncl ht z)⟩
  | @blue k l t q N p A B H _ _ hq hn hh call ih =>
    intro g hg X Y hx hy hr bad
    rcases blueOrDense g X q with he | ⟨i,hi,hi'⟩
    · rcases call g hg X (hn.trans hx) he with r|b
      · exact bad.1 (smallIncl Finset.subset_union_left r)
      exact bad.2.2 b
    have hstep := sub_le_sub (mul_le_mul_of_nonneg_left hx (sub_pos.mpr hq).le) (le_refl (1:ℝ))
    exact ih g hg _ Y (hh.trans (hstep.trans hi'.le)) hy
      (retainedRestrict hr (smallNbrSub ..)) (avoidBlue hg hi bad)
  | @stop k l t n m e p L M a h s c d x y D b δ A B src hD hc hx hy hb hr hw hd ha hB cost =>
    intro g hg X Y hX hY rows bad
    have est := scaledPage hc hg (raisePage e (lineSound src)) (by positivity)
      (by positivity) (by positivity) hb hr hw bad
    have z := retainedCost hc.2.1 est (by exact_mod_cast hB.trans_le hY) rows hd
    apply cost.not_ge
    exact le_trans (by gcongr) z

theorem rateFromBook {q C : ℝ} {k : ℕ} (hc : 2 ≤ C) (hq : q < 1/2)
    (hsize : 1 ≤ (1-2*q)*C^k) (pr : BookProof (.host k k q (C^k))) :
    (smallRamsey (k+1) (k+1):ℝ) ≤ C^(k+1) := by
  have c1 : 1 ≤ C := by linarith
  have cn := one_le_pow₀ c1 (n := k)
  refine (ramseyFromBound (zero_le_one.trans cn) ?_).trans ?_
  · intro g hg S bad
    by_contra! big
    have size := hsize.trans (mul_le_mul_of_nonneg_left big.le (by linarith))
    have d := denseAlternative (p := q) (δ := 0) g (X := S) (by simpa using size)
    simp only [add_zero] at d
    rcases d with r|b
    · exact bad (soundBook pr g hg S big.le r)
    · exact swapBad bad (soundBook pr _ (swapSymm hg) S big.le b)
  · rw [pow_succ]
    linarith only [cn,mul_le_mul_of_nonneg_left hc (zero_le_one.trans cn)]

theorem familyRate {q C : ℝ} (hc : 2 ≤ C) (hq : q < 1/2)
    (pr : ∀ᶠ k : ℕ in Filter.atTop, BookProof (.host k k q (C^k))) :
    ∀ᶠ k : ℕ in Filter.atTop, (smallRamsey (k+1) (k+1):ℝ) ≤ C^(k+1) := by
  have hq0 : 0 < 1-2*q := by linarith
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < C by linarith)).eventually
    (Filter.eventually_ge_atTop (1/(1-2*q)))
  filter_upwards [h,pr] with k hk cert
  apply rateFromBook hc hq _ cert
  rw [mul_comm]
  exact (div_le_iff₀ hq0).mp hk

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.soundBook
#print axioms DiagonalRamseyBookDescent.rateFromBook
#print axioms DiagonalRamseyBookDescent.familyRate
