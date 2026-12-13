import MortonSilverman1D.AnchorPoolAndAvoidance
import MortonSilverman1D.PairCollisionAveraging

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped Classical
open Finset Function

noncomputable def markCost {T I : Type} [Fintype I] (e : T → T → ℝ) (x : I → T) : ℝ :=
  (∑ i, ∑ j, e (x i) (x j)) / 2

/-- Half the ordered sum counts each unordered collision once. -/
theorem markCost_eq_triangular {I T : Type} [Fintype I] [LinearOrder I]
    (e : T → T → ℝ) (hsymm : ∀ a b, e a b = e b a) (hdiag : ∀ a, e a a = 0)
    (x : I → T) :
    markCost e x = ∑ i, ∑ j with i < j, e (x i) (x j) := by
  let t (i j : I) := if i < j then e (x i) (x j) else 0
  have h (i j : I) : e (x i) (x j) = t i j + t j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [t, h, h.not_gt]
    · subst j; simp [t, hdiag]
    · simp [t, h, h.not_gt, hsymm (x i) (x j)]
  have ht : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j := sum_comm
  unfold markCost
  conv_lhs => simp only [h, sum_add_distrib]
  rw [ht]
  simp_rw [sum_filter]
  change ((∑ i, ∑ j, t i j) + ∑ i, ∑ j, t i j) / 2 = ∑ i, ∑ j, t i j
  ring

section Mean
variable {T I : Type}

private theorem swapPair {a b c d : T} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm T, p a = c ∧ p b = d := by
  let q := Equiv.swap a c
  have hq : q a = c := Equiv.swap_apply_left _ _
  have hne : c ≠ q b := hq ▸ q.injective.ne hab
  exact ⟨q.trans (Equiv.swap (q b) d), by
    rw [Equiv.trans_apply, hq, Equiv.swap_apply_of_ne_of_ne hne hcd],
    Equiv.swap_apply_left _ _⟩

variable [Fintype T] [Fintype I]

private noncomputable def visits (i j : I) (z : T × T) : ℝ :=
  ∑ x : I ↪ T, if (x i, x j) = z then 1 else 0

private theorem visits_eq (i j : I) {a b c d : T} (hab : a ≠ b) (hcd : c ≠ d) :
    visits i j (a,b) = visits i j (c,d) := by
  obtain ⟨p, hp, hq⟩ := swapPair hab hcd
  apply Fintype.sum_equiv ((Equiv.refl I).embeddingCongr p)
  intro x
  change (if (x i, x j) = (a,b) then (1:ℝ) else 0) =
    if (p (x i), p (x j)) = (c,d) then 1 else 0
  simp [← hp, ← hq]

private theorem offDiagSum (c : ℝ) :
    (∑ i : I, ∑ j : I, if i = j then (0:ℝ) else c) =
      Fintype.card I * ((Fintype.card I : ℝ) - 1) * c := by
  have h (i j : I) : (if i = j then (0:ℝ) else c) =
      c - (if i = j then c else 0) := by split <;> simp
  simp_rw [h, sum_sub_distrib, Fintype.sum_ite_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem marginal (e : T → T → ℝ) (hdiag : ∀ x, e x x = 0)
    (hL : Fintype.card I ≤ Fintype.card T) {i j : I} (hij : i ≠ j) :
    (∑ x : I ↪ T, e (x i) (x j)) =
      Fintype.card (I ↪ T) * pairAvg univ e := by
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le hL
  let c := visits i j (u i, u j)
  have hv (a b : T) : visits i j (a,b) = if a = b then 0 else c := by
    split
    · subst b
      unfold visits
      apply sum_eq_zero
      intro x _
      exact ite_eq_right fun h => x.injective.ne hij <|
        (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
    · exact visits_eq i j ‹a ≠ b› (u.injective.ne hij)
  have hsum (f : T → T → ℝ) :
      (∑ x : I ↪ T, f (x i) (x j)) =
        ∑ a, ∑ b, visits i j (a,b) * f a b := by
    let g (z : T × T) := visits i j z * f z.1 z.2
    refine Eq.trans ?_ (Fintype.sum_prod_type g)
    unfold g visits
    simp_rw [sum_mul]
    rw [sum_comm (γ := T × T)]
    simp
  have hcard := hsum (fun _ _ => 1)
  simp_rw [hv, mul_one] at hcard
  rw [offDiagSum, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcard
  have htwo : (2:ℝ) ≤ Fintype.card T := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr
      (show Nontrivial T from ⟨u i, u j, u.injective.ne hij⟩)
  have h₁ : (Fintype.card T : ℝ) ≠ 0 := by linarith
  have h₂ : (Fintype.card T : ℝ) - 1 ≠ 0 := by linarith
  rw [hsum e, hcard, pairAvg, card_univ]
  have aux (a b : T) : visits i j (a,b) * e a b = c * e a b := by
    rw [hv]
    split
    · subst b; simp [hdiag]
    · rfl
  simp_rw [aux, ← mul_sum]
  field_simp

/-- The two-mark marginal is uniform. Summing it over index pairs gives the exact mean. -/
theorem injective_mark_mean (e : T → T → ℝ) (hdiag : ∀ x, e x x = 0)
    (hL : Fintype.card I ≤ Fintype.card T) :
    (∑ x : I ↪ T, markCost e x) / Fintype.card (I ↪ T) =
      (Fintype.card I).choose 2 * pairAvg univ e := by
  have hpos : 0 < Fintype.card (I ↪ T) :=
    Fintype.card_pos_iff.mpr (Embedding.nonempty_of_card_le hL)
  have h (i j : I) : (∑ x : I ↪ T, e (x i) (x j)) =
      if i = j then 0 else Fintype.card (I ↪ T) * pairAvg univ e := by
    split
    · subst j; simp [hdiag]
    · exact marginal e hdiag hL ‹i ≠ j›
  unfold markCost
  rw [← sum_div, sum_comm]
  simp_rw [sum_comm (γ := I ↪ T) (α := I), h, offDiagSum, Nat.cast_choose_two]
  field_simp

end Mean

section Selection
variable {T K : Type} [Field K] {m : ℕ}

private def headMarks (y : Fin 3 ⊕ Fin m ↪ T) : Fin 3 ↪ T :=
  ⟨fun i => y (.inl i), y.injective.comp Sum.inl_injective⟩

private def tailMarks (y : Fin 3 ⊕ Fin m ↪ T) (i : Fin m) : T := y (.inr i)

def goodMarks (G : MvPolynomial (Fin m) K) (τ : ℝ)
    (h : (Fin 3 ↪ T) → T → ℝ) (z : (Fin 3 ↪ T) → T → K)
    (y : Fin 3 ⊕ Fin m ↪ T) : Prop :=
  (∀ i, τ ≤ h (headMarks y) (tailMarks y i)) ∧
    MvPolynomial.eval (z (headMarks y) ∘ tailMarks y) G ≠ 0

variable [Fintype T]

private theorem embeddingCardLe :
    Fintype.card (Fin 3 ⊕ Fin m ↪ T) ≤ Fintype.card (Fin 3 ↪ T) * Fintype.card T ^ m := by
  let f (x : Fin 3 ⊕ Fin m ↪ T) := (headMarks x, tailMarks x)
  have hf : Injective f := by
    intro x y h
    ext i
    cases i with
    | inl i => exact DFunLike.congr_fun (congrArg Prod.fst h) i
    | inr i => exact congrFun (congrArg Prod.snd h) i
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private theorem poolChoices {U : Type} [Fintype U] {G : MvPolynomial (Fin m) K}
    {ι : U → K} (hi : Injective ι) (hG : G ≠ 0)
    (hs : 2 * (G.totalDegree + m.choose 2) + 1 ≤ Fintype.card U) :
    (1 / 2 : ℝ) * (Fintype.card U : ℝ) ^ m ≤
      (Nat.card {x : Fin m → U // Injective x ∧ MvPolynomial.eval (ι ∘ x) G ≠ 0} : ℝ) := by
  rw [Nat.card_eq_fintype_card]
  exact vandermonde_avoidance_card_ge hi hG le_rfl hs

set_option maxHeartbeats 800000 in
theorem goodMarks_card_ge
    (G : MvPolynomial (Fin m) K) (hG : G ≠ 0)
    (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hsize : ((2 * (G.totalDegree + m.choose 2) + 1 : ℕ) : ℝ) ≤ ρ * Fintype.card T)
    (h : (Fin 3 ↪ T) → T → ℝ) (z : (Fin 3 ↪ T) → T → K)
    (ha : ∀ a i, h a (a i) = 0) (hz : ∀ a, Set.InjOn (z a) {x | τ ≤ h a x})
    (hp : ∀ a, ρ * Fintype.card T ≤ (Nat.card {x // τ ≤ h a x} : ℝ)) :
    (ρ / 2) ^ m / 2 * Fintype.card (Fin 3 ⊕ Fin m ↪ T) ≤
      (Fintype.card {y // goodMarks G τ h z y} : ℝ) := by
  let U (a : Fin 3 ↪ T) := {x // τ ≤ h a x}
  let ι (a : Fin 3 ↪ T) : U a → K := fun x => z a x.val
  let W (a : Fin 3 ↪ T) :=
    {x : Fin m → U a // Injective x ∧ MvPolynomial.eval (ι a ∘ x) G ≠ 0}
  have hw (a : Fin 3 ↪ T) :
      (ρ / 2) ^ m / 2 * (Fintype.card T : ℝ) ^ m ≤ (Fintype.card (W a) : ℝ) := by
    have hi : Injective (ι a) :=
      fun x y hxy => Subtype.ext (hz a x.property y.property hxy)
    have hu : ρ * Fintype.card T ≤ (Fintype.card (U a) : ℝ) := by
      simpa only [Nat.card_eq_fintype_card] using hp a
    have hs : 2 * (G.totalDegree + m.choose 2) + 1 ≤ Fintype.card (U a) := by
      exact_mod_cast hsize.trans hu
    have hgrid := poolChoices hi hG hs
    rw [← Nat.card_eq_fintype_card (α := W a)]
    refine le_trans ?_ hgrid
    rw [div_mul_eq_mul_div, ← mul_pow, div_mul_eq_mul_div]
    have hy := pow_le_pow_left₀ (by positivity : 0 ≤ ρ * Fintype.card T / 2)
      (by linarith [show 0 ≤ ρ * (Fintype.card T : ℝ) by positivity] :
        ρ * Fintype.card T / 2 ≤ (Fintype.card (U a) : ℝ)) m
    linarith
  -- Zero anchor heights make every high tuple disjoint from its anchors.
  let join (a : Fin 3 ↪ T) (x : W a) : Fin 3 ⊕ Fin m ↪ T :=
    ⟨Sum.elim a (fun i => (x.val i).val), a.injective.sumElim
      (Subtype.val_injective.comp x.property.1) (by
        intro i j heq
        have hhigh := (x.val j).property
        rw [← heq, ha] at hhigh
        exact hτ.not_ge hhigh)⟩
  let f : (Σ a, W a) → {y // goodMarks G τ h z y} :=
    fun w => ⟨join w.1 w.2, fun i => (w.2.val i).property, w.2.property.2⟩
  have hf : Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ hxy
    have hjoin : join a x = join b y := congrArg Subtype.val hxy
    have hab : a = b := congrArg headMarks hjoin
    subst b
    have he : x = y := by
      apply Subtype.ext
      funext i
      exact Subtype.ext (DFunLike.congr_fun hjoin (Sum.inr i))
    rw [he]
  -- Count the disjoint union over anchors before forgetting the high-point proofs.
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hc
  calc
    _ ≤ (ρ / 2) ^ m / 2 * (Fintype.card (Fin 3 ↪ T) * (Fintype.card T : ℝ) ^ m) := by
      gcongr
      exact_mod_cast embeddingCardLe
    _ = ∑ _ : Fin 3 ↪ T, (ρ / 2) ^ m / 2 * (Fintype.card T : ℝ) ^ m := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ ∑ a, (Fintype.card (W a) : ℝ) := sum_le_sum fun a _ => hw a
    _ ≤ _ := by exact_mod_cast hc

private theorem finiteMarkov {Y : Type} [Fintype Y] (P : Y → Prop) (f : Y → ℝ)
    (hn : 0 < Fintype.card Y) (hf : ∀ y, 0 ≤ f y)
    (p B : ℝ) (hp : 0 < p)
    (hc : p / 2 * Fintype.card Y ≤ (Fintype.card {y // P y} : ℝ))
    (hm : (∑ y, f y) / Fintype.card Y = B) :
    ∃ y, P y ∧ f y ≤ 2 * B / p := by
  have hN : (0:ℝ) < Fintype.card Y := by exact_mod_cast hn
  have hpos : 0 < Fintype.card {y // P y} := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < p / 2 * Fintype.card Y) hc
  have := Fintype.card_pos_iff.mp hpos
  have hB : 0 ≤ B := hm ▸ div_nonneg (sum_nonneg fun i _ => hf i) hN.le
  by_contra! hbad
  have hlt := sum_lt_sum_of_nonempty univ_nonempty
    (fun y _ => hbad y.val y.property : ∀ y : {y // P y}, y ∈ univ → 2 * B / p < f y.val)
  rw [sum_const, card_univ, nsmul_eq_mul] at hlt
  have hle : (∑ y : {y // P y}, f y.val) ≤ ∑ y, f y := by
    rw [← Fintype.sum_subtype_add_sum_subtype P f]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)
  have h := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * B / p)).trans_lt
    (hlt.trans_le hle)
  rw [(div_eq_iff hN.ne').mp hm] at h
  field_simp at h
  linarith

theorem lemma6_markov_selection
    (G : MvPolynomial (Fin m) K) (hG : G ≠ 0)
    (e : T → T → ℝ) (he : ∀ x y, 0 ≤ e x y) (hdiag : ∀ x, e x x = 0)
    (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ) (hL : m + 3 ≤ Fintype.card T)
    (hsize : ((2 * (G.totalDegree + m.choose 2) + 1 : ℕ) : ℝ) ≤ ρ * Fintype.card T)
    (h : (Fin 3 ↪ T) → T → ℝ) (z : (Fin 3 ↪ T) → T → K)
    (ha : ∀ a i, h a (a i) = 0) (hz : ∀ a, Set.InjOn (z a) {x | τ ≤ h a x})
    (hp : ∀ a, ρ * Fintype.card T ≤ (Nat.card {x // τ ≤ h a x} : ℝ)) :
    ∃ (a : Fin 3 ↪ T) (x : Fin m → T), Injective (Sum.elim a x) ∧
      (∀ i, τ ≤ h a (x i)) ∧ MvPolynomial.eval (z a ∘ x) G ≠ 0 ∧
      markCost e (Sum.elim a x) ≤ 2 * ((m+3).choose 2 : ℝ) / (ρ/2)^m * pairAvg univ e := by
  have hcard : Fintype.card (Fin 3 ⊕ Fin m) = m + 3 := by simp [add_comm]
  have hlen := hcard.trans_le hL
  have hpos := Fintype.card_pos_iff.mpr (Embedding.nonempty_of_card_le hlen)
  have hn (x : Fin 3 ⊕ Fin m ↪ T) : 0 ≤ markCost e x :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => he _ _) (by norm_num)
  obtain ⟨y, hy, hcost⟩ := finiteMarkov _ _ hpos hn ((ρ / 2)^m) _ (by positivity)
    (goodMarks_card_ge G hG ρ τ hρ hτ hsize h z ha hz hp) (injective_mark_mean e hdiag hlen)
  have hy' : Sum.elim (headMarks y) (tailMarks y) = y := by funext i; cases i <;> rfl
  refine ⟨headMarks y, tailMarks y, hy' ▸ y.injective, hy.1, hy.2, ?_⟩
  rw [hy']
  rw [hcard] at hcost
  exact hcost.trans_eq (by ring)

end Selection

open Filter

noncomputable def markJ (d m : ℕ) : ℝ :=
  2 * ((m+3).choose 2 : ℝ) / (poolRho d / 2)^m

theorem markJ_pos (d m : ℕ) : 0 < markJ d m := by
  have : 0 < (m+3).choose 2 := Nat.choose_pos (by omega)
  unfold markJ poolRho
  positivity

/-- Divide numerator and denominator by d^k. The only asymptotic inputs
are the geometric limits with polynomial factors of degrees zero and one. -/
theorem iterationError_tendsto {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    Tendsto (fun k => iterationError d k A) atTop (nhds 0) := by
  have h : 1 < (d : ℝ) := by exact_mod_cast show 1 < d from hd
  let c := 2 * ((d : ℝ) - 1) * A + 2 * Real.log d
  have hn := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).const_mul c
  have hb := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    (tendsto_pow_const_div_const_pow_of_one_lt 0 h)
  have ht := hn.div hb (by norm_num)
  rw [mul_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hq : 1 < (d : ℝ)^k := one_lt_pow₀ h (by omega)
  have hne : (d : ℝ)^k - 1 ≠ 0 := by linarith
  have hpos : 0 < (d : ℝ)^k := by linarith
  simp only [Pi.div_apply, iterationError, Nat.cast_pow, Real.log_pow, pow_one, pow_zero, c]
  field_simp

theorem choose_iteration {d : ℕ} (hd : 2 ≤ d) (A J : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ J * iterationError d k A ≤ 1 / 2 := by
  have ht := (iterationError_tendsto hd A).const_mul J
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))).exists

private theorem closeHeight {H C C₀ cost M J E d a : ℝ}
    (hM : 0 < M) (hm : C₀ + 1 < M / 4)
    (hE : J * E ≤ 1 / 2) (ha : a * (4 * J * d) ≤ 1)
    (hH : 1 ≤ H) (hcost : cost ≤ J * ((2 * (d * a) + E) * H))
    (hin : 1 / 2 * (M * H) ≤ C₀ * H + cost + C) :
    H ≤ 4 * C / M := by
  have hH' : 0 ≤ H := by linarith
  have h1 : J * (2 * (d * a) + E) ≤ 1 := by linarith only [hE, ha]
  have h2 := mul_le_mul_of_nonneg_right h1 hH'
  have h3 := mul_le_mul_of_nonneg_right hm.le hH'
  apply (le_div_iff₀ hM).mpr
  linarith only [hin, hcost, h2, h3]

theorem section4_parameter_choice_and_height_bound (d : ℕ) (hd : 2 ≤ d) (A C₀ : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ C₀ + 1 < m * poolLambda d / 4 ∧
      ∀ (C : ℝ) (g : ℕ), ∃ (k : ℕ) (a : ℝ) (l : ℕ),
      1 ≤ k ∧ 2 ≤ d^k ∧ 0 < a ∧ a ≤ 1 ∧ 4*d ≤ l ∧ d^k ≤ l ∧ m+3 ≤ l ∧
      ((2*(g + m.choose 2)+1 : ℕ) : ℝ) ≤ poolRho d * l ∧
      ∀ H cost : ℝ, 1 ≤ H →
        cost ≤ markJ d m * ((2 * (d * a) + iterationError d k A) * H) →
        1/2 * (m * (poolLambda d * H)) ≤ C₀ * H + cost + C →
        H ≤ 4*C / (m * poolLambda d) := by
  have hlam : 0 < poolLambda d := by unfold poolLambda; positivity
  have hρ : 0 < poolRho d := by unfold poolRho; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max (0 : ℝ) (4 * (C₀ + 1) / poolLambda d))
  have hm0 : 0 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hm1 : 0 < m := by exact_mod_cast hm0
  have hm2 : C₀ + 1 < m * poolLambda d / 4 := by
    linarith only [(div_lt_iff₀ hlam).mp ((le_max_right _ _).trans_lt hm)]
  refine ⟨m, hm1, hm2, ?_⟩
  intro C g
  let J := markJ d m
  have hJ : 0 < J := markJ_pos d m
  obtain ⟨k, hk, hE⟩ := choose_iteration hd A J
  have hq := hd.trans (Nat.le_self_pow (by omega : k ≠ 0) d)
  have hd' : 0 < d := by omega
  let a := min 1 (1 / (4 * J * d))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a * (4 * J * d) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let u := 2 * (g + m.choose 2) + 1
  obtain ⟨n, hn⟩ := exists_nat_ge ((u : ℝ) / poolRho d)
  obtain ⟨r, _⟩ := exists_nat_ge (2 * ((m : ℝ) + 3) / poolRho d)
  let l := 4 * d + d^k + (m+3) + n + r
  refine ⟨k, a, l, hk, hq, ha, min_le_left _ _, by unfold l; omega,
    by unfold l; omega, by unfold l; omega, ?_, ?_⟩
  · have hnl : n ≤ l := by unfold l; omega
    rw [mul_comm (poolRho d)]
    exact (div_le_iff₀ hρ).mp (hn.trans (by exact_mod_cast hnl : (n : ℝ) ≤ l))
  · intro H cost hH hcost hin
    rw [← mul_assoc (m : ℝ)] at hin
    exact closeHeight (by positivity) hm2 hE ha' hH hcost hin

