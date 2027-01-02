module
public import SparseProgressionsJ4.CoreLemmasProjection
public import SparseProgressionsJ4.CoreLemmasDensity
public import SparseProgressionsJ4.CoreLemmasFourier
public import SparseProgressionsJ4.CoreLemmasLocal
public import SparseProgressionsJ4.CoreLemmasGrid
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

def loss (C : ℝ) := 6*C/(1-decay)^2 + 4*C

theorem meanSquare {α β : Type} [DecidableEq β] (s : Finset α) (b : Finset β)
    (F : α → β → ℝ) (a x y u w : β → ℝ) (bin₁ bin₂ : β → ℕ)
    (R main tail : α → ℝ) {v C : ℝ} (hv : 0 < v) (h : v ≤ 1) (hc : 0 ≤ C)
    (hx : BandInput b bin₁ x v C) (hy : BandInput b bin₂ y v C)
    (hu : ∑ j ∈ b, u j ≤ C * rate v / (1-decay)^2)
    (hw : ∑ j ∈ b, w j ≤ C * rate v / (1-decay)^2)
    (prod : ∀ j ∈ b, a j^2 ≤ x j*y j + u j + w j)
    (orth : ∀ j ∈ b, ∀ k ∈ b, ∑ i ∈ s, F i j * F i k = if j = k then (s.card:ℝ) else 0)
    (inv : ∀ i ∈ s, R i - main i = (∑ j ∈ b, a j * F i j) + tail i)
    (ht : TailInput s tail v C) :
    ∑ i ∈ s, (R i-main i)^2 ≤ s.card * (loss C * rate v) ∧
    ∑ i ∈ s, (R i-main i)^2 ≤ s.card * (2 * loss C * coarse v) := by
  have ha := convolutionBudget b a x y u w (collect b bin₁ x hv h hc hx)
    (collect b bin₂ y hv h hc hy) hu hw prod
  have ht' := ht.tailMoment.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rateLower hv h) hc) (Nat.cast_nonneg _))
  have H : ∑ i ∈ s, (R i-main i)^2 ≤
      ∑ i ∈ s, (2*(∑ j ∈ b, a j * F i j)^2 + 2*tail i^2) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [inv i hi]
    nlinarith [sq_nonneg ((∑ j ∈ b, a j * F i j)-tail i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, parseval s b F a orth] at H
  have hm : ∑ i ∈ s, (R i-main i)^2 ≤ s.card * (loss C * rate v) := by
    unfold loss
    simp only [div_eq_mul_inv] at ha ⊢
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s.card)]
  refine ⟨hm, hm.trans ?_⟩
  rw [mul_assoc (2:ℝ), mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (compareRate hv h)
    (by unfold loss; positivity)) (Nat.cast_nonneg _)

theorem densityOne (s : ℕ → Finset ℕ) (error : ℕ → ℕ → ℝ)
    (L T J : ℕ → ℝ) (hl : ∀ n, 0 < L n) (ht : ∀ n, 0 < T n)
    (hj : ∀ n, 0 < J n) (C : ℝ) {ε : ℝ} (he : 0 < ε)
    (lim : Filter.Tendsto (fun n => L n * T n ^ 2 / J n ^ 4) Filter.atTop Filter.atTop)
    (bound : ∀ᶠ n in Filter.atTop, ∑ i ∈ s n, error n i ^ 2 ≤
      (s n).card * (C * coarse (J n ^ 2 / (T n * Real.sqrt (L n))))) :
    Filter.Tendsto (fun n => (∑ i ∈ s n, error n i ^ 2) / (s n).card)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => (((s n).filter fun i => ε ≤ |error n i|).card : ℝ) / (s n).card)
      Filter.atTop (nhds 0) := by
  let v := fun n => J n ^ 2 / (T n * Real.sqrt (L n))
  have hv (n : ℕ) : 0 < v n := by
    unfold v
    have := hl n
    have := ht n
    have := hj n
    positivity
  have g := (rateLimit hv (parameterLimit L T J hl ht hj lim)).const_mul C
  rw [mul_zero] at g
  have H : Filter.Tendsto (fun n => (∑ i ∈ s n, error n i ^ 2) / (s n).card)
      Filter.atTop (nhds 0) := by
    have ga := g.abs
    rw [abs_zero] at ga
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ga
      (Filter.Eventually.of_forall (fun n => by positivity))
    filter_upwards [bound] with n hn
    by_cases e : (s n).card = 0
    · simp [e]
      positivity
    have hp : (0:ℝ) < (s n).card := by exact_mod_cast Nat.pos_of_ne_zero e
    exact ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hn)).trans (le_abs_self _)
  refine ⟨H, ?_⟩
  have g' := H.div_const (ε^2)
  rw [zero_div] at g'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g'
    (Filter.Eventually.of_forall (fun n => by positivity))
  filter_upwards with n
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (markov (s n) (error n) he) (Nat.cast_nonneg _)

theorem positiveProportion (s : Finset ℕ) (R σ : ℕ → ℝ) {J T D P E c : ℝ}
    (hj : 0 < J) (ht : 0 < T) (he : 0 < E) (hc : 0 < c) (hd : 0 < D)
    (threshold : (1 + 2*E/c)^2 * J^2 ≤ s.card*T)
    (principal : 3*c*(s.card*T) ≤ P)
    (lift : ZeroBand ((∑ i ∈ s, R i)*T) P J s.card T E)
    (cap : ∀ i ∈ s, |R i| ≤ σ i)
    (moment : ∑ i ∈ s, σ i ^ 2 ≤ s.card * D^2) :
    (c/D)^2 * s.card ≤ ((s.filter fun i => c/D * σ i ≤ R i).card : ℝ) := by
  apply survivors s R σ hc hd _ cap moment
  let z := Real.sqrt (s.card*T)
  have hz : z^2 = s.card*T := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have h1 : (1+2*E/c)*J ≤ z := by
    rw [← mul_pow, ← hz] at threshold
    nlinarith
  have h2 : c*J + 2*E*J ≤ c*z := by
    have h := mul_le_mul_of_nonneg_left h1 hc.le
    field_simp at h
    linarith
  have h3 : J ≤ z := by nlinarith
  have h4 := (abs_le.mp lift.lift).1
  change -(E*(J*z+J^2)) ≤ _ at h4
  apply le_of_mul_le_mul_right _ ht
  nlinarith [mul_le_mul_of_nonneg_right h2 hz0,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ E*J by positivity),
    congrArg (fun x => c*x) hz]

theorem finiteSharpness (pairs : Finset (ℤ × ℤ)) (Q H L : ℤ) (hQ : 0 < Q)
    (color : ℤ → Prop)
    (stage : ∀ a ∈ pairs, ∃ d : ℤ, |d| ≤ L ∧ a.1+a.2 = H+Q*d ∧
      (a.1%Q = a.2%Q → 2*Q*L < |2*a.1-H|) ∧
      (a.1%Q = a.2%Q → 2*Q*L < |2*a.2-H|)) :
    (∀ p, weight Q H color p = 0 ∨ weight Q H color p = 2) ∧
    ∑ a ∈ pairs, weight Q H color a.1 * weight Q H color a.2 = 0 := by
  constructor
  · intro p
    unfold weight
    split <;> simp
  · apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨d,hd,h,hp,hq⟩ := stage a ha
    exact (erase color hQ hd h hp hq).2

-- The reflected half-circle test after reducing phases modulo one.
def phaseWeight (t : ℝ) : ℕ := if 0 < Int.fract t ∧ Int.fract t < 1/2 then 2 else 0

theorem reflectedZero (x y : ℝ) (h : ∃ m : ℤ, x+y = m) :
    phaseWeight x * phaseWeight y = 0 := by
  obtain ⟨m,hm⟩ := h
  unfold phaseWeight
  split_ifs with hx hy
  · have h1 : (0:ℝ) < Int.fract x + Int.fract y := by linarith [hx.1, hy.1]
    have h2 : Int.fract x + Int.fract y < 1 := by linarith [hx.2, hy.2]
    rw [Int.fract, Int.fract] at h1 h2
    have ha : 0 < m-⌊x⌋-⌊y⌋ := by exact_mod_cast
      (show (0:ℝ) < m-(⌊x⌋:ℝ)-⌊y⌋ by linarith)
    have hb : m-⌊x⌋-⌊y⌋ < 1 := by exact_mod_cast
      (show (m:ℝ)-(⌊x⌋:ℝ)-⌊y⌋ < 1 by linarith)
    omega
  all_goals simp

theorem reflectedTarget (s : Finset ℤ) (H : ℤ) (θ : ℤ → ℝ)
    (mirror : ∀ p ∈ s, ∃ m : ℤ, θ p + θ (H-p) = m) :
    ∑ p ∈ s, phaseWeight (θ p) * phaseWeight (θ (H-p)) = 0 :=
  Finset.sum_eq_zero fun p hp => reflectedZero _ _ (mirror p hp)

theorem segmentBudget {J T L A Y n m : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (scaleBound : L*T ≤ A*J^2) (block : n ≤ 2*m*L) :
    Y*(J^2+n*T) ≤ (1+2*m*A)*Y*J^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right block ht) (J^2)) hy)
  linarith [mul_le_mul_of_nonneg_left scaleBound (show 0 ≤ 2*m*Y by positivity)]

theorem rotationBudget {J T L A n : ℝ} (scaleBound : L*T^2 ≤ A*J^4)
    (block : n ≤ 2*L) : n*T^2 ≤ 2*A*J^4 := by
  linarith [mul_le_mul_of_nonneg_right block (sq_nonneg T)]


-- Small prime endpoints keep their old weights. Their new partners are forced out.
noncomputable def stageWeight (Q H L B : ℤ) (old : ℤ → ℕ) (color : ℤ → Prop)
    (p : ℤ) : ℕ := by
  classical
  exact if p ≤ B then old p else
    if (∃ d : ℤ, |d| ≤ L ∧ H+Q*d-p ≤ B) ∨
      (p%Q = (H-p)%Q ∧ |2*p-H| ≤ 2*Q*L) then 0 else weight Q H color p

theorem stageErasure (Q H L B : ℤ) (old : ℤ → ℕ) (color : ℤ → Prop)
    (hQ : 0 < Q) (large : 2*B < H-Q*L) :
    let w := stageWeight Q H L B old color
    (∀ p ≤ B, w p = old p) ∧ (∀ p > B, w p = 0 ∨ w p = 2) ∧
    ∀ d : ℤ, |d| ≤ L → ∀ s : Finset ℤ,
      ∑ p ∈ s, w p * w (H+Q*d-p) = 0 := by
  intro w
  refine ⟨fun p hp => by simp [w, stageWeight, hp], ?_, ?_⟩
  · intro p hp
    simp only [w, stageWeight, ite_eq_right (not_le.mpr hp), weight]
    split_ifs <;> simp
  intro d hd s
  have low : 2*B < H+Q*d := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hQ.le]
  have aux (p q : ℤ) (he : p+q = H+Q*d) (hp : w p ≠ 0) :
      p ≤ B ∨ (B < q ∧ w p = weight Q H color p ∧
        (p%Q = q%Q → 2*Q*L < |2*p-H|)) := by
    by_cases h : p ≤ B
    · exact Or.inl h
    right
    simp only [w, stageWeight, ite_eq_right h] at hp ⊢
    split at hp
    · contradiction
    next hn =>
      rw [ite_eq_right hn]
      have heq : (H-p)%Q = q%Q := by
        rw [show H-p = q+(-d)*Q by linarith, Int.add_mul_emod_self_right]
      refine ⟨?_,rfl,?_⟩
      · by_contra! hh
        exact hn (Or.inl ⟨d,hd,by linarith⟩)
      · intro hh
        exact lt_of_not_ge fun ha => hn (Or.inr ⟨hh.trans heq.symm,ha⟩)
  apply Finset.sum_eq_zero
  intro p _
  let q := H+Q*d-p
  change w p * w q = 0
  have e : p+q = H+Q*d := by unfold q; ring
  by_cases hp : w p = 0
  · simp [hp]
  by_cases hq : w q = 0
  · simp [hq]
  rcases aux p q e hp with h|⟨_,ep,ap⟩ <;>
    rcases aux q p (by linarith) hq with g|⟨g,eq,aq⟩
  · linarith
  · omega
  · omega
  · rw [ep,eq]
    exact (erase color hQ hd e ap (fun hh => aq hh.symm)).2

-- Pass from a family of smooth cutoffs to the ordinary normalized error.
theorem removeCutoffs (s : ℕ → Finset ℕ) (x : ℕ → ℕ → ℝ)
    (y : ℝ → ℕ → ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (approximation : ∀ δ : ℝ, 0 < δ → δ < 1/8 →
      ∀ᶠ n in Filter.atTop, ∀ i ∈ s n, |x n i - y δ n i| ≤ A * δ)
    (smooth : ∀ δ : ℝ, 0 < δ → δ < 1/8 →
      Filter.Tendsto (fun n => (∑ i ∈ s n, y δ n i ^ 2) / (s n).card)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (∑ i ∈ s n, x n i ^ 2) / (s n).card)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := min (1/16:ℝ) (Real.sqrt ε / (4*(A+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ < 1/8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb : A*δ ≤ Real.sqrt ε / 4 := by
    have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(A+1))).mp
      (show δ ≤ Real.sqrt ε / (4*(A+1)) from min_le_right _ _)
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  rw [div_pow, Real.sq_sqrt he.le] at hsq
  filter_upwards [approximation δ hd hu, (smooth δ hd hu).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with n hn hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases h : (s n).card = 0
  · simpa [h] using he
  have hp : (0:ℝ) < (s n).card := by exact_mod_cast Nat.pos_of_ne_zero h
  have hs : ∑ i ∈ s n, x n i^2 ≤ ∑ i ∈ s n, (2*y δ n i^2 + 2*(A*δ)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    have g := pow_le_pow_left₀ (abs_nonneg _) (hn i hi) 2
    rw [sq_abs] at g
    nlinarith [sq_nonneg (x n i-2*y δ n i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  rw [div_lt_iff₀ hp] at hy ⊢
  linarith [mul_le_mul_of_nonneg_left hsq hp.le, mul_pos he hp]

end
end SparseProgressionsJ4
