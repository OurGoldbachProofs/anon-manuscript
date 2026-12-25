import CondensedDeep.UpperBands

/-! Group cost and packing, simultaneously for every column subset. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

lemma pack_vote [DecidableEq I] (hs : s.card = 15) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) :
    Packed v z t (block φ C z s t)
      (root (mass u s) * root (mass v t)) ((1-gainRate)*mass u s) := by
  obtain ⟨e,d,he,hd,hsave⟩ := joint_vote hs hu t C hC (fun j => root (v j))
    (fun j => root_nn (hv j))
  let f := ∑ i ∈ s, (e i*u i) • φ i
  have hf : ‖f‖ ≤ mass u s := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,he,one_mul,abs_of_nonneg (hu i)]
    exact mul_le_of_le_one_right (hu _) (hφ i)
  have hd' : ‖∑ j ∈ t, d j • z j‖ ≤ mass v t := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd j hj)).trans (hz j)
  let D (j) := d j • f
  refine ⟨column φ C s - D,?_,?_⟩
  · rw [block,bill_sub,sub_sub_cancel,bill_shared z t f d,← root_mul (mass_nn hu _)
      (mass_nn hv _)]
    exact (Fits.atom ..).mono (root_mono (by positivity)
      (mul_le_mul hf hd' (norm_nonneg _) (mass_nn hu _)))
  refine le_trans ?_ hsave
  apply sum_le_sum
  intro j _
  refine mul_le_mul_of_nonneg_left ?_ (root_nn (hv j))
  have hr : (column φ C s - D) j =
      column φ (fun i l => C i l-d l*(e i*u i)) s j := by
    ext x
    simp [D,f,column,mul_sum,sum_sub_distrib,sub_mul,mul_assoc]
  rw [hr]
  exact column_norm hφ s j

variable {U V X Y A : ℝ}

lemma vote_cost (B : Band) (hp : 0 < P) (hq : 0 < Q) (hu : 0 < U) (hv : 0 ≤ V)
    (hx : 0 ≤ X) (hbal : P^2*V ≤ 100002/100000*(Q^2*U))
    (hbig : 15*B.density^2*U^2 ≤ P^2*X) :
    root X*root V ≤ B.fee*potential P*potential Q/U*X := by
  have hf := B.fee_pos
  have h₁ := potential_nn P
  have h₂ := potential_nn Q
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow,root_cube hx,root_cube hv,mul_pow,div_pow,mul_pow,mul_pow,
    potential_cube hp.le,potential_cube hq.le,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hu _)]
  have hc := pow_le_pow_left₀ (show 0 ≤ 15*B.density^2*U^2 by positivity) hbig 2
  have hd := mul_le_mul_of_nonneg_right hbal (show 0 ≤ X*U^3 by positivity)
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ B.fee^3*Q^2*X by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hd,he,mul_le_mul_of_nonneg_right B.charge
    (show 0 ≤ U^4*Q^2*X by positivity)]

lemma charge_tangent (hx : 0 ≤ X) (hy : 0 < Y) (hv : 0 ≤ V)
    (he : root Y*root V ≤ A*Y) :
    root X * root V ≤ A/3*(X+2*Y) := by
  have ht := root_tangent hx hy.le
  have h₁ := mul_le_mul_of_nonneg_right ht (root_nn hy.le)
  have h₂ : 3*Y*root X ≤ (X+2*Y)*root Y := by
    linarith only [h₁,congrArg (fun t => t*root X) (root_cube hy.le)]
  apply le_of_mul_le_mul_right _ hy
  linarith only [mul_le_mul_of_nonneg_right h₂ (root_nn hv),
    mul_le_mul_of_nonneg_left he (show 0 ≤ X+2*Y by positivity)]

variable [DecidableEq I] {r : Finset I}

lemma pack_many (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i)
    (hy : 0 < Y) (he : root Y*root (mass v t) ≤ A*Y)
    (k : ℕ) (hc : r.card = 15*k) :
    Packed v z t (block φ C z r t)
      (A/3*(mass u r+2*k*Y)) ((1-gainRate)*mass u r) := by
  induction k generalizing r with
  | zero =>
    have hh := pack_none (s := r) (t := t) hv hφ (z := z) (fun i _ j _ => hC i j)
    have hr : r = ∅ := card_eq_zero.mp (by simpa using hc)
    simpa [hr,mass] using hh
  | succ k ih =>
    obtain ⟨p,hp,hk⟩ := exists_subset_card_eq (by omega : 15 ≤ r.card)
    have hrest : (r \ p).card = 15*k := by rw [card_sdiff_of_subset hp,hk,hc]; omega
    have ha := pack_vote hk hu hv hφ hz (t := t) (fun i _ j _ => hC i j)
    have hm : mass u (r \ p) + mass u p = mass u r := sum_sdiff hp
    rw [block_rows hp]
    refine (ha.add hv (ih hrest)).mono hv ?_ ?_
    · push_cast
      linarith only [charge_tangent (mass_nn hu p) hy (mass_nn hv t) he,
        congrArg (fun x => A*x) hm]
    linarith only [hm,congrArg (fun x => gainRate*x) hm]

theorem pack_uniform (h : Profile u s L P U) (hv : ∀ j, 0 ≤ v j)
    (hq : 0 < Q) (hbal : P^2*mass v t ≤ 100002/100000*(Q^2*U))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) :
    ∃ (X : ℝ) (B : Band), 0 ≤ X ∧ X ≤ U ∧ B.portion*U ≤ X ∧
      ∀ l ⊆ t, Packed v z l (block φ C z s l)
        (B.fee*potential P*potential Q/U*X) (U - gainRate*X) := by
  obtain ⟨k,p,B,hp,hcard,hportion,hdensity⟩ := h.purchase
  have ht := h.positive
  have hu := h.active
  have hd := B.dens_pos
  let Y := 15*B.density^2*U^2/P^2
  let A := B.fee*potential P*potential Q/U
  have hy : 0 < Y := by unfold Y; positivity
  have hh : 15*B.density^2*U^2 ≤ P^2*Y := by
    unfold Y
    rw [mul_div_cancel₀ _ (sq_pos_of_pos ht).ne']
  have ha : 0 ≤ A := by
    have := B.fee_pos
    have := potential_nn P
    have := potential_nn Q
    unfold A
    positivity
  have hmass : mass u p ≤ U := h.weight ▸
    (show mass u p ≤ mass u s from sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => h.nonneg i))
  refine ⟨mass u p,B,mass_nn h.nonneg _,hmass,hportion,fun l hl => ?_⟩
  have hv' : mass v l ≤ mass v t := sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => hv j)
  have hc := vote_cost B ht hq hu (mass_nn hv l) hy.le
    ((mul_le_mul_of_nonneg_left hv' (sq_nonneg P)).trans hbal) hh
  have h₁ := pack_many h.nonneg hv hφ hz hC hy hc k hcard
  have h₂ := pack_none (s := s \ p) (t := l) hv hφ (z := z) (fun i _ j _ => hC i j)
  have hm : mass u (s \ p)+mass u p = U := (show mass u (s \ p)+mass u p = mass u s from
    sum_sdiff hp).trans h.weight
  have hky : (k:ℝ)*Y ≤ mass u p := by
    unfold Y
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos ht)]
    linarith only [hdensity]
  rw [block_rows hp]
  refine (h₁.add hv h₂).mono hv ?_ (by linarith only [hm])
  change A/3*(_+2*k*Y)+0 ≤ A*_
  linarith only [mul_le_mul_of_nonneg_left hky ha]

end CondensedDeep
