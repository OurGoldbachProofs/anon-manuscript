import TwistCompatibility.Genus2.PadicGeneral.DivQuadratic

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

variable {z w : Fin 5 → SC}

theorem eta_offset (hd : d ≠ 0) (hu : u.Monic) (hn : u.natDegree = 2)
    (ha : ∀ a, eval a u ≠ 0) (hz : Factors r d x z) (i : Fin 5) :
    eta (offset u x (r i)) =
      symbol (bit (-1 : ZMod p)) (cl (eval x u)) (z i + cl d) +
      symbol (bit (-1 : ZMod p)) (descent r d u i) (z i + cl d) := by
  have ht : mark (offset u x (r i)).re (z i + cl d) := by
    rw [offset_value]
    change mark (x-r i) _
    intro h
    rw [hz.2 i (sub_ne_zero.mp h),add_right_comm,twice,zero_add]
  have hs : mark (offset u x (r i)).im 0 := by
    rw [offset_value]
    exact fun _ => (cl_square one_ne_zero IsSquare.one).symm
  have he : (offset u x (r i)).norm ≠ 0 := by rw [offset_norm hu hn]; exact ha _
  rw [eta_mark (ha x) he ht hs,add_zero,offset_norm hu hn,descent,regular,
    ite_eq_right (ha _),hn,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd)) (ha _),
    cl_square (pow_ne_zero _ (neg_ne_zero.mpr hd)) (IsSquare.sq _),zero_add]

theorem sym_right (e : 𝔽) (a b c : SC) :
    symbol e c (a+b) = symbol e c a + symbol e c b := by
  simp [symbol]
  ring

theorem sym_zero (e : 𝔽) (a : SC) (hz : ∑ i, z i = 0) :
    (∑ i, symbol e (z i) a) = 0 ∧ (∑ i, symbol e a (z i)) = 0 := by
  have he : symbol e (∑ i, z i) a = ∑ i, symbol e (z i) a := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,sym_add]
  have hf : symbol e a (∑ i, z i) = ∑ i, symbol e a (z i) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,sym_right]
  rw [← he,← hf,hz]
  simp [symbol]

theorem quadratic_pair (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : u.Monic) (hn : u.natDegree = 2) (h : u ∣ v^2 - polynomial r d)
    (ha : ∀ a, eval a u ≠ 0) (hz : Factors r d x z) :
    pairing (bit (-1 : ZMod p)) (descent r d u) z = 0 := by
  have he := character_square hp hd hu hn h ha x
  simp only [eta_offset hd hu hn ha hz,sym_right,Finset.sum_add_distrib,
    (sym_zero _ _ hz.1).2,(sym_zero _ _ (zero_sum hr hd hu h)).1,add_zero,zero_add] at he
  have ht (a : 𝔽) : ∑ _ : Fin 5, a = a := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      CharTwo.add_self_eq_zero]
  rw [ht,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at he
  exact he

theorem nonsplit_quad (h : Reduced r d u v) (hs : ¬u.Splits) :
    u.natDegree = 2 ∧ ∀ a, eval a u ≠ 0 := by
  have hn := h.2.1
  have hu := h.1
  constructor
  · have ht : ¬u.natDegree ≤ 1 := fun he => hs (Splits.of_natDegree_le_one he)
    omega
  intro a ha
  obtain ⟨b,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot u a from ha)
  have hb := (monic_X_sub_C _).of_mul_monic_left hu
  rw [(monic_X_sub_C _).natDegree_mul hb,natDegree_X_sub_C] at hn
  exact hs ((Splits.X_sub_C _).mul (Splits.of_natDegree_le_one (by omega)))

/-- An arbitrary reduced divisor, including a closed quadratic point, pairs
trivially with every rational point. -/
theorem divisor_point (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : Reduced r d u v) (hz : z ∈ rows r d) :
    pairing (bit (-1 : ZMod p)) (descent r d u) z = 0 := by
  by_cases hs : u.Splits
  · exact image_orthogonal hp hr hd (split_mem hr hd h.1 h.2.2.2 hs) (Submodule.subset_span hz)
  obtain ⟨hn,ha⟩ := nonsplit_quad h hs
  obtain ⟨x,_,_,hx⟩ := hz
  exact quadratic_pair hp hr hd h.1 hn h.2.2.2 ha hx

theorem orthogonal_span (e : 𝔽) {s : Set (Fin 5 → SC)}
    (h : ∀ z ∈ s, pairing e z w = 0) (hz : z ∈ Submodule.span 𝔽 s) : pairing e z w = 0 := by
  induction hz using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp [pairing,symbol]
  | add a b _ _ ha hb => rw [add_pair,ha,hb,add_zero]
  | smul c a _ ha =>
    rcases (show ∀ c : 𝔽, c = 0 ∨ c = 1 by decide +kernel) c with rfl|rfl
    · simp [pairing,symbol]
    rw [one_smul,ha]

theorem divisor_pair (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hz : z ∈ divisorSpan r d) (hw : w ∈ image r d) :
    pairing (bit (-1 : ZMod p)) z w = 0 := by
  refine orthogonal_span _ ?_ hz
  rintro _ ⟨u,v,h,rfl⟩
  rw [symm]
  refine orthogonal_span _ ?_ hw
  intro a ha
  rw [symm]
  exact divisor_point hp hr hd h ha

theorem span_trace (hr : Function.Injective r) (hd : d ≠ 0) (hz : z ∈ divisorSpan r d) :
    ∑ i, z i = 0 := by
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,v,h,rfl⟩ := ha
    exact zero_sum hr hd h.1 h.2.2.2
  | zero => simp
  | add a b _ _ ha hb => simp [Finset.sum_add_distrib,ha,hb]
  | smul c a _ ha => simp [← Finset.smul_sum,ha]

end TwistCompatibility.Genus2.PadicGeneral.Mumford
