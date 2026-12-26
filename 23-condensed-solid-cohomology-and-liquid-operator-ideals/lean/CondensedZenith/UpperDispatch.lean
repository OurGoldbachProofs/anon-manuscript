import CondensedZenith.UpperSevenPay
import CondensedZenith.UpperTriplePay
import CondensedZenith.UpperSeven
import CondensedZenith.UpperThree

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut)

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {w D : ℝ}

def rowPay (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J) (r : ℝ) :=
  cost v t (factor u s) (large v t (factor u s) r)

def offer (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J)
    (φ : I → E →L[ℝ] ℝ) (z : J → G) (M : I → J → ℝ) (r D : ℝ) :=
  Fits (block φ M z s (large v t (factor u s) r))
    ((rowPay u s v t r-D)*totalCost u s v t)

variable [DecidableEq I] [DecidableEq J]

def NoCut (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J)
    (φ : I → E →L[ℝ] ℝ) (z : J → G) (M : I → J → ℝ) :=
  ∀ b ⊆ t, ∀ q : ℝ, Fits (block φ M z s b) (q*totalCost u s v t) →
    ∀ p ⊆ s, 1 ≤ q + cost u s (factor v t) p *
      root (load v t (factor u s) (t \ b)/load v t (factor u s) t) +
      potential (height u s (s \ p))*potential (height v t (t \ b))

lemma accept (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hm : NoCut u s v t φ z M) (hw : 0 < w) (hf : offer u s v t φ z M w D) :
    JointCut u s (factor v t) v t (factor u s) w D ∧ 0 ≤ gap v t (factor u s) w-w*D := by
  have h := hm _ (large_sub w) _ hf
  constructor
  · intro x _
    have he := h _ (large_sub (u := u) (L := factor v t) x)
    rw [rem_large,rem_large] at he
    exact he
  have he := h ∅ (empty_subset _)
  have hz' : cost u s (factor v t) ∅ = 0 := by simp [cost,pay]
  have h₁ : potential (height u s s) = 1 :=
    mul_right_cancel₀ hu.credit_pos.ne' ((height_credit hu.length s).trans (one_mul _).symm)
  rw [hz',zero_mul,add_zero,rem_large,sdiff_empty,h₁,one_mul] at he
  unfold rowPay at he
  rw [hv.gap_eq]
  linarith only [mul_le_mul_of_nonneg_left he hw.le,
    potential_tangent hw.le (height_nn v t (small v t (factor u s) w))]

lemma basic_offer (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (r : ℝ) : offer u s v t φ z M r 0 := by
  unfold offer rowPay
  rw [sub_zero,cost_total hu.length hv.length hu.pos,mul_comm]
  exact by_cols hv.nn hφ hz (fun i _ j _ => hM i j)

lemma free_cut (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (hm : NoCut u s v t φ z M) :
    ∀ r, 0 < r → JointCut u s (factor v t) v t (factor u s) r 0 :=
  fun r hr => (accept hu hv hm hr (basic_offer hu hv hφ hz hM r)).1

lemma choose_offer (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i) :
    ∃ (W : Window) (A : Rebate) (w Z : ℝ), Valid W A ∧
      A.gain W.R ≤ A.gain Z ∧ A.gain Z ≤ 1/10 ∧
      (1-4/5*A.gain W.R)*target (spent u s (factor v t)) <
        W.b*proceeds (A.gain Z) (A.net w Z) W.a ∧
      ∀ r, r ≤ 49/100 → offer u s v t φ z M r (A.gain Z*(rowPay u s v t r-1)+A.net w Z) := by
  have hb := balance hu hv
  have hn' := (bank_bounds hv).1.trans (bank_bounds hv).2
  have hd : deficit u s (factor v t) ≤ 88/100000 := by linarith only [hb.small,hn']
  rcases le_total (density u s) (1900/100000) with ha|ha
  · have hs : ∃ k : ℕ, 0 < k ∧ 64/1000 ≤ (↑(7*k):ℝ)*density u s ∧
        (↑(7*k):ℝ)*density u s ≤ 133/1000 := by
      rcases le_total (7*density u s) (129/1000) with h|h
      · obtain ⟨k,hk,hl,hr⟩ := CondensedApex.Roll.choose_size (den_pos hu.nn hu.pos) h
        exact ⟨k,hk,hl,by linarith only [hr]⟩
      exact ⟨1,by decide,by norm_num; linarith only [h],by norm_num; linarith only [ha]⟩
    obtain ⟨k,hk,hl,hr⟩ := hs
    obtain ⟨W,hW,hW',l,c,F,H⟩ := allSeven (by linarith only [hl] :
      (6400:ℝ)/100000 ≤ ↑(7*k)*density u s) (by linarith only [hr])
    obtain ⟨p,hp,hc,hR,hg,hg',he⟩ := H.valid.select hu hd (hd.trans H.spend)
      (show 0 < 7*k by omega) (Or.inl H.flat) rfl hW hW'
    refine ⟨W,_,_,_,H.valid,hg,hg',he,?_⟩
    exact fun r h => sparse_offer hu hv hφ hz hM H k hp hc hR (by linarith only [h] : r ≤ 3/4)
  obtain ⟨W,hW,hW',r,a,b,F,Q,H⟩ := allThree ha hb.limit
  have hh : deficit u s (factor v t) ≤ W.d := by
    linarith only [H.spend,hb.small,hb.second,pow_le_pow_left₀ H.valid.span.1.le hW 2]
  obtain ⟨p,hp,hc,hR,hg,hg',he⟩ := H.valid.select hu hd hh
    (by decide : 0 < 3) (Or.inr rfl) (show 3*density u s = (↑(3:ℕ):ℝ)*density u s by norm_num) hW hW'
  refine ⟨W,_,_,_,H.valid,hg,hg',he,?_⟩
  exact fun _ h => dense_offer hu hv hφ hz hM H hp hc hW hW' hR h

theorem exclude (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (hm : NoCut u s v t φ z M)
    (h0 : cap u s (factor v t) v t (factor u s) ≤ target (spent u s (factor v t))) : False := by
  obtain ⟨W,A,w,Z,h,hg,hg',ht,hf⟩ := choose_offer hu hv hφ hz hM
  refine forbid hu hv (balance hu hv).small h0 h.domain.2.1 hg hg' h.radius.1
    (h.radius.2.1.trans (by norm_num)) h.radius.2.2.1 h.radius.2.2.2 ht
    (free_cut hu hv hφ hz hM hm) ?_
  intro r hr hr'
  apply accept hu hv hm hr
  rw [max_def]
  split
  · exact basic_offer hu hv hφ hz hM r
  exact hf _ (hr'.le.trans h.radius.2.1)

end CondensedZenith.Cost
