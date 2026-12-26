import TwistCompatibility.Genus2.MumfordV6.Window

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {k a e t b : ℚ_[p]}

theorem match_center (hk : k ≠ 0) (ha : ‖a-b‖^2 ≤ ‖k‖) :
    ∃ u : ZMod p, ‖b+digit p (k.valuation/2) u - a‖^2 < ‖k‖ := by
  rcases ha.lt_or_eq with h|h
  · exact ⟨0,by simpa [digit,norm_sub_rev] using h⟩
  have hn : a-b ≠ 0 := by
    intro he
    exact (norm_ne_zero_iff.mpr hk) (by simpa [he] using h.symm)
  have he : ((a-b)^2).valuation = k.valuation := by
    rw [← norm_pow] at h
    exact le_antisymm (depth_le (pow_ne_zero _ hn) hk h.ge) (depth_le hk (pow_ne_zero _ hn) h.le)
  rw [Padic.valuation_pow] at he
  obtain ⟨u,_,hu⟩ := digit_error hn
  refine ⟨u,?_⟩
  rw [← h,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_rev,← sub_sub,
    show k.valuation/2 = (a-b).valuation by omega]
  exact hu

theorem match_radicand (hp : p ≠ 2) (hk : ¬ IsSquare k) (ht : ‖k-t‖ < ‖k‖) :
    ¬ IsSquare t ∧ ∃ s : ℚ_[p], s ≠ 0 ∧ k = t*s^2 ∧ ‖t‖*‖1-s‖^2 < ‖k‖ := by
  have h := norm_dom ht
  rw [sub_sub_cancel] at h
  have ht' : t ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ norm_ne_zero_iff.mpr (center hk))
  have hb : ‖k/t-1‖ < 1 := by
    rw [div_sub_one ht',norm_div,h,div_lt_iff₀ (norm_pos_iff.mpr (center hk)),one_mul]
    exact ht
  obtain ⟨s,he,hs,hn⟩ := close_root hp hb
  have hm : k = t*s^2 := by rw [he,mul_div_cancel₀ _ ht']
  refine ⟨fun h' => hk (hm.symm ▸ h'.mul (IsSquare.sq s)),s,hn,hm,?_⟩
  rw [h,norm_sub_rev]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (center hk)) (by
    simpa using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hs)

/-- Simultaneous preservation of the existence of an ordinate and of the
whole norm vector by one digit of the center and one digit of the radicand. -/
theorem move (hp : p ≠ 2) (he : e ≠ 0) (hk : ¬ IsSquare k)
    (ht : ‖k-t‖ < ‖k‖) (hb : ‖b-a‖^2 < ‖k‖)
    (h : ∃ v, Reduced r e (poly a k) v) :
    ¬ IsSquare t ∧ IsSquare (aeval (abscissa b t) (polynomial r e)) ∧
      descent r e (poly a k) = vector r (abscissa b t) := by
  obtain ⟨hn,s,hs,hm,hl⟩ := match_radicand hp hk ht
  let x : Ext t := ⟨a,s⟩
  have hx : x.im ≠ 0 := hs
  have hp' : poly a k = poly x.re (t*x.im^2) := by rw [hm]
  rw [hp'] at h ⊢
  have hw : ‖(abscissa b t-x).norm‖ < ‖t‖*‖x.im‖^2 := by
    rw [norm_exact hp hn,max_lt_iff,← norm_pow x.im,← norm_mul,show t*x.im^2 = k from hm.symm]
    exact ⟨hb,hl⟩
  obtain ⟨hz,hy⟩ := nearby hp hn r e hw ((hit_iff hx).mpr h)
  exact ⟨hn,hz,(center_descent he hn hx).trans hy.symm⟩

def samples (r : Fin 5 → ℚ_[p]) : Finset (ℚ_[p] × ℚ_[p]) :=
  (Finset.Icc (2*low r) (2*high r)).biUnion fun n =>
    (Finset.univ : Finset (Fin 5 × ZMod p × ZMod p)).image fun ij =>
      (r ij.1 + digit p (n/2) ij.2.1,digit p n ij.2.2)

theorem samples_card (r : Fin 5 → ℚ_[p]) :
    (samples r).card ≤ (2*high r+1-2*low r).toNat * (5*(p*p)) := by
  unfold samples
  refine Finset.card_biUnion_le.trans ?_
  have hc := Finset.sum_le_sum (s := Finset.Icc (2*low r) (2*high r))
    (fun n _ => Finset.card_image_le (s := Finset.univ)
      (f := fun ij : Fin 5 × ZMod p × ZMod p =>
        (r ij.1 + digit p (n/2) ij.2.1,digit p n ij.2.2)))
  simpa [Finset.sum_const,Int.card_Icc,ZMod.card] using hc

def valid (r : Fin 5 → ℚ_[p]) (e : ℚ_[p]) (q : ℚ_[p] × ℚ_[p]) : Prop :=
  ¬ IsSquare q.2 ∧ IsSquare (aeval (abscissa q.1 q.2) (polynomial r e))

def entry (r : Fin 5 → ℚ_[p]) (q : ℚ_[p] × ℚ_[p]) : Five :=
  vector r (abscissa q.1 q.2)

theorem sample_mem (i : Fin 5) (s t : ZMod p) {n : ℤ} (h : n ∈ Finset.Icc (2*low r) (2*high r)) :
    (r i+digit p (n/2) s,digit p n t) ∈ samples r := by
  rw [samples,Finset.mem_biUnion]
  refine ⟨n,h,?_⟩
  rw [Finset.mem_image]
  exact ⟨(i,s,t),Finset.mem_univ _,rfl⟩

attribute [local irreducible] samples

theorem find_sample (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0)
    {u v : ℚ_[p][X]} (hu : Reduced r e u v) (hs : ¬u.Splits)
    (hn : descent r e u ≠ 0) :
    ∃ q ∈ samples r, valid r e q ∧ descent r e u = entry r q := by
  obtain ⟨a,k,hk,rfl⟩ := complete_square hu hs
  have hz := zero_sum hr he hu.1 hu.2.2.2
  rw [abscissa_descent he hk] at hz hn
  obtain ⟨h,i,hi⟩ := window hp hr hk hz hn
  obtain ⟨s,ha⟩ := match_center (center hk) hi
  obtain ⟨t,_,hb⟩ := digit_error (center hk)
  obtain ⟨hw,hv,hy⟩ := move (r := r) (a := a) (k := k) hp he hk hb ha ⟨v,hu⟩
  refine ⟨(r i+digit p (k.valuation/2) s,digit p k.valuation t),?_,⟨hw,hv⟩,hy⟩
  exact sample_mem i s t h

theorem sample_reduced (he : e ≠ 0) {q : ℚ_[p] × ℚ_[p]} (h : valid r e q) :
    (∃ v, Reduced r e (poly q.1 q.2) v) ∧ descent r e (poly q.1 q.2) = entry r q := by
  refine ⟨?_,abscissa_descent he h.1⟩
  have hn : (abscissa q.1 q.2).im ≠ 0 := one_ne_zero
  simpa [abscissa] using (hit_iff hn).mp h.2

end TwistCompatibility.Genus2.MumfordV6.Quadratic
