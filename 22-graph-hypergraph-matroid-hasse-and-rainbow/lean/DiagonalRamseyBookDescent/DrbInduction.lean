import Mathlib
import DiagonalRamseyBookDescent.DrbChoice
import DiagonalRamseyBookDescent.DrbBooks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {k l t n m e : ℕ} {X Y : Finset ℕ} {v : ℕ}
  {x y b D C p L M a h s c d : ℝ}

def pageLine (x y D : ℝ) : Prop :=
  ∀ g : SmallColor, smallSym g → ∀ (S : Finset ℕ) (k l : ℕ),
    ¬ smallGood g S (k+1) (l+1) → (S.card:ℝ) ≤ D*x^k*y^l

theorem pageClassical (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x+y ≤ x*y) : pageLine x y 1 := by
  intro g hg S k l h
  rw [one_mul]
  exact classicalPage hg (avoidInitial h) hx hy hxy

def powerLine (e : ℕ) (x y D : ℝ) : Prop :=
  ∀ g : SmallColor, smallSym g → ∀ (S : Finset ℕ) (k l : ℕ),
    ¬ smallGood g S (k+1) (l+1) → (S.card:ℝ)^(e+1) ≤ D*x^k*y^l

theorem raisePage (e : ℕ) (hp : pageLine x y D) :
    powerLine e (x^(e+1)) (y^(e+1)) (D^(e+1)) := by
  intro g hg S k l h
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) S.card) (hp g hg S k l h) (e+1)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm k,mul_comm l,pow_mul,pow_mul] at b
  exact b

def score (n m : ℕ) (g : SmallColor) (p : ℝ) (X Y : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  energy m X (row n (centered (edgeOf g true) p) Y w)

def budget (n m e : ℕ) (g : SmallColor) (p : ℝ) (X Y : Finset ℕ) (K : ℝ) : Prop :=
  ∀ w : ℕ → ℝ, 0 ≤ w → score n m g p X Y w ≤ mass n Y w ^ (n*(e+1)) * K

theorem budgetEmpty (n m e : ℕ) (g : SmallColor) (p : ℝ) (Y : Finset ℕ) {K : ℝ} (hk : 0 ≤ K) :
    budget n m e g p ∅ Y K := by
  intro w hw
  simp only [score, energy, Finset.sum_empty]
  exact mul_nonneg (pow_nonneg (massNonneg n Y hw) _) hk

theorem redParent (deg : m+1 = (n+1)*(e+1)) {K U : ℝ} {w : ℕ → ℝ} (hw : 0 ≤ w)
    (hv : v ∈ X) (hp : 0 < p) (hq : p < mass n (Y.filter (edgeOf g true v)) w)
    (hr : budget n m e g p (smallNbr g true X v) (smallNbr g true Y v) U)
    (hK : U + (Y.card:ℝ)^(e+1) ≤ L * K) :
    score n m g p (X.filter fun i => ¬edgeOf g false v i) (Y.filter (edgeOf g true v)) w ≤
      L * mass n (Y.filter (edgeOf g true v)) w ^ (n*(e+1)) * K := by
  let T := Y.filter (edgeOf g true v)
  let R := X.filter fun i => ¬edgeOf g false v i
  have ht : T = smallNbr g true Y v := nbrEq ..
  have hv' : v ∈ R := Finset.mem_filter.mpr ⟨hv,by simp [edgeOf]⟩
  have r : score n m g p (R.erase v) T w ≤ mass n T w ^ (n*(e+1)) * U := by
    rw [ht, nbrPartition]
    exact hr w hw
  have ob := oneRowBound n (centered (edgeOf g true) p) v T hw
    (by intro j _; unfold centered; split <;> linarith) (hp.trans hq)
  have bnd := pow_le_pow_left₀ (pow_nonneg (le_max_right _ _) _) ob (e+1)
  rw [← pow_mul, ← deg, mul_pow, ← pow_mul] at bnd
  have m0 := pow_nonneg (massNonneg n T hw) (n*(e+1))
  have htcard : (T.card:ℝ) ≤ (Y.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (edgeOf g true v) Y)
  have k1 := mul_le_mul_of_nonneg_right (show U+(T.card:ℝ)^(e+1) ≤ L*K by exact (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) htcard _)).trans hK) m0
  change score n m g p R T w ≤ L * mass n T w ^ (n*(e+1)) * K
  unfold score energy at r ⊢
  rw [← Finset.sum_erase_add _ _ hv']
  linarith only [r,bnd,k1]

theorem budgetStep {K U W : ℝ} (hc : ticket n m e p L M a h s c d) (hk : 0 ≤ K) (hL : 0 ≤ L)
    (hK : U + (Y.card:ℝ)^(e+1) ≤ L*K) (hW : W ≤ M*K)
    (hr : ∀ i ∈ X, budget n m e g p (smallNbr g true X i) (smallNbr g true Y i) U)
    (hb : ∀ i ∈ X, budget n m e g p (smallNbr g false X i) Y W) :
    budget n m e g p X Y K := by
  intro w hw
  let A := centered (edgeOf g true) p
  have hn := hc.1
  have deg := hc.2.1
  rcases (massNonneg n Y hw).eq_or_lt with mw|mw
  · unfold score
    rw [zeroMassRow hn _ hw mw.symm, ← mw, zero_pow (by positivity : n*(e+1) ≠ 0), zero_mul]
    simp [energy]
  obtain ⟨z,hz,h1,hm⟩ := peakWeights hn deg X A hw mw
  suffices h : energy m X (row n A Y z) ≤ K from
    (hm w hw).trans (mul_le_mul_of_nonneg_left h (pow_pos mw _).le)
  by_contra! fk
  have fp := hk.trans_lt fk
  obtain ⟨i, hi, hq⟩ := pivotExists hn deg (edgeOf g true) p hz h1 hm fp
  have bb := hc.2.2.2.2.2.2.1
  apply chargeSplit (edgeOf g true i) (edgeOf g false i) hc hz h1 hm fp hq.le
  · exact redParent deg hz hi hc.2.2.1 hq (hr i hi) (hK.trans (mul_le_mul_of_nonneg_left fk.le hL))
  intro u hu
  have h' := hb i hi u hu
  rw [nbrEq]
  have u0 := pow_nonneg (massNonneg n Y hu) (n*(e+1))
  refine h'.trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left fk.le bb.le)) u0

theorem bookInduction (hc : ticket n m e p L M a h s c d) (hg : smallSym g)
    (hpage : powerLine e x y D) (hD : 0 < D) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
    (hr : C+D*x ≤ L*C*x) (hw : 1 ≤ M*b)
    (h : avoiding g X Y k l t) : budget n m e g p X Y (C*x^k*y^l*b^t) := by
  have bp := zero_lt_one.trans_le hb
  have lp : 0 ≤ L := by
    by_contra! neg
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg hC) hx
    have := mul_pos hD hx
    linarith only [hr,hC,hneg,this]
  induction k generalizing X Y t with
  | zero =>
    have ex : X = ∅ := by
      by_contra e
      exact h.1 (smallIncl Finset.subset_union_left
        (smallOne X g true (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e))))
    rw [ex]
    exact budgetEmpty _ _ _ _ _ _ (by positivity)
  | succ k ih =>
    induction t generalizing X with
    | zero =>
      have ex : X = ∅ := by
        by_contra e
        exact h.2.2 (smallOne X g false
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)))
      rw [ex]
      exact budgetEmpty _ _ _ _ _ _ (by positivity)
    | succ t j =>
      refine budgetStep (U := C*x^k*y^l*b^(t+1)) (W := C*x^(k+1)*y^l*b^t)
        hc (by positivity) lp ?_ ?_ (fun i hi => ih (avoidRed hg hi h)) (fun i hi => j (avoidBlue hg hi h))
      · have page := hpage g hg Y (k+1) l (fun h1 =>
          h1.elim (fun q => h.1 (smallIncl Finset.subset_union_right q)) h.2.1)
        have e := mul_le_mul_of_nonneg_right hr
          (show 0 ≤ x^k*y^l*b^(t+1) by positivity)
        have e' := mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n := t+1))
          (show 0 ≤ D*x^(k+1)*y^l by positivity)
        rw [pow_succ x] at page e' ⊢
        linarith only [e,e',page]
      · have e := mul_le_mul_of_nonneg_right hw
          (show 0 ≤ C*x^(k+1)*y^l*b^t by positivity)
        rw [pow_succ b]
        linarith only [e]

theorem scaledPage (hc : ticket n m e p L M a h s c d) (hg : smallSym g)
    (hpage : powerLine e x y D) (hD : 0 < D)
    (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
    (hr : 100000+x ≤ L*100000*x) (hw : 1 ≤ M*b)
    (h : avoiding g X Y k l t) :
    budget n m e g p X Y (100000*D*x^k*y^l*b^t) :=
  bookInduction hc hg hpage hD (by positivity) hx hy hb
    (by linarith only [mul_le_mul_of_nonneg_right hr hD.le]) hw h

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.pageClassical
#print axioms DiagonalRamseyBookDescent.raisePage
#print axioms DiagonalRamseyBookDescent.budgetEmpty
#print axioms DiagonalRamseyBookDescent.redParent
#print axioms DiagonalRamseyBookDescent.budgetStep
#print axioms DiagonalRamseyBookDescent.bookInduction
#print axioms DiagonalRamseyBookDescent.scaledPage
