import CondensedDeep.IdentityEnvelope
import CondensedDeep.IdentityTensor

noncomputable section
namespace CondensedDeep.Bootstrap
open CondensedAnalytic.OperatorIdeals.C3
open Filter Topology

set_option maxRecDepth 4096

def width (a : ℝ) (r : ℕ) := ⌊Envelope.peak a * (r:ℝ)^2⌋₊ + 2*r+50
def dim (a : ℝ) (r : ℕ) := r^2 + width a r

lemma dimension_margin {a x : ℝ} (h₁ : 7/18 ≤ a) (h₂ : a ≤ 2/5)
    (hx : Envelope.update a < x) {r : ℕ} (hr : 1 ≤ r)
    (hk : 100/(x-Envelope.update a) < r) :
    (↑(dim a r+width a r+32+1):ℝ) < (dim a r:ℝ)*x := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp' := zero_lt_one.trans_le hp
  have ha : 0 ≤ Envelope.peak a := le_trans (by norm_num) (Envelope.peak_bounds h₁ h₂).1
  have hf : (width a r:ℝ) ≤ Envelope.peak a*(r:ℝ)^2 + 2*r + 50 := by
    unfold width
    push_cast
    exact add_le_add (add_le_add (Nat.floor_le (by positivity)) le_rfl) le_rfl
  have hd : (dim a r:ℝ) = (r:ℝ)^2+width a r := by unfold dim; push_cast; rfl
  have hs : (width a r:ℝ) ≤ dim a r * (Envelope.peak a / (1+Envelope.peak a)) + 2*r+50 := by
    rw [hd]
    apply le_of_mul_le_mul_right _ (show 0 < 1+Envelope.peak a by positivity)
    rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ (show 1+Envelope.peak a ≠ 0 by positivity)]
    linarith only [hf,ha,mul_nonneg hp'.le ha]
  have hd' : (r:ℝ)^2 ≤ dim a r := by rw [hd]; exact le_add_of_nonneg_right (by positivity)
  have hxy := sub_pos.mpr hx
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hxy).mp hk) hp'
  have hm' := mul_le_mul_of_nonneg_right hd' hxy.le
  unfold Envelope.update at hm hm'
  push_cast
  linarith only [hs,hm,hm',hp]

theorem expn_le
    (a : ℝ) (h₁ : 7/18 ≤ a) (h₂ : a ≤ 2/5)
    (h : ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, ∀ q : ℕ, Nat.Prime q → 11 ≤ q → 4*r ≤ q →
      2*(2*r+1)^8 < q → ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (u : ℝ),
        Fintype.card D = q^dim a r ∧ 0 ≤ u ∧ HalfCost (eye (ι := D)) u ∧
        u ≤ C*(q:ℝ)^(dim a r + width a r + 32)) :
    Tensor.expn ≤ Envelope.update a := by
  apply le_of_forall_gt
  intro x hx
  obtain ⟨r,hr⟩ := exists_nat_gt (100/(x-Envelope.update a))
  have hr0 : 0 < (r:ℝ) := lt_trans (div_pos (by norm_num) (sub_pos.mpr hx)) hr
  have hr' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hr0.ne')
  have hdim := dimension_margin h₁ h₂ hx hr' hr
  obtain ⟨C,hC⟩ := h r hr'
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (11+4*r+m+2*(2*r+1)^8)
  obtain ⟨D,fd,dd,u,hcard,_,hu,hcost⟩ := hC q hq' (by omega) (by omega) (by omega)
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq2 : 2 ≤ Fintype.card D := by
    rw [hcard]
    exact (show 2 ≤ q by omega).trans (Nat.le_self_pow (by unfold dim width; omega) q)
  have hd : 1 < (Fintype.card D:ℝ) := by exact_mod_cast (show 1 < Fintype.card D by omega)
  have hpos : 0 < u :=
    lt_of_lt_of_le (by positivity) ((pointwise_lower hq2).trans (N_upper rfl hu))
  have hmem : Real.logb (Fintype.card D) u ∈ Tensor.Orders := ⟨D,fd,dd,u,hq2,hpos,hu,rfl⟩
  apply (csInf_le Tensor.bounded hmem).trans_lt
  rw [Real.logb_lt_iff_lt_rpow hd hpos,hcard,Nat.cast_pow,
    ← Real.rpow_natCast_mul (zero_lt_one.trans hq1).le]
  refine hcost.trans_lt (lt_trans ?_ (Real.rpow_lt_rpow_of_exponent_lt hq1 hdim))
  rw [Real.rpow_natCast,pow_succ,mul_comm C]
  have hc : C < (q:ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ q by omega))
  exact mul_lt_mul_of_pos_left hc (by positivity)

theorem update_closed {b : ℝ} (h₁ : 8/5 ≤ b) (h₂ : b < 29/18)
    (h : ∀ a : ℝ, 7/18 ≤ a → a < 2-b → b ≤ Envelope.update a) :
    b ≤ Envelope.update (2-b) := by
  have ha : 2-b ≤ 2/5 := by linarith only [h₁]
  have ha' : 7/18 < 2-b := by linarith only [h₂]
  have hd := (Envelope.denom_pos ha).ne'
  have hp : ContinuousAt Envelope.peak (2-b) := by
    have hn : ContinuousAt Envelope.numer (2-b) := by unfold Envelope.numer; fun_prop
    have hden : ContinuousAt Envelope.denom (2-b) := by unfold Envelope.denom; fun_prop
    exact hn.div hden hd
  have he : 1+Envelope.peak (2-b) ≠ 0 := by
    linarith only [(Envelope.peak_bounds ha'.le ha).1]
  have hc : ContinuousAt Envelope.update (2-b) :=
    continuousAt_const.add (hp.div (continuousAt_const.add hp) he)
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (2-b)) hc.tendsto)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha')] with a h₃ h₄
  exact h a (le_of_lt h₄) h₃

end CondensedDeep.Bootstrap
