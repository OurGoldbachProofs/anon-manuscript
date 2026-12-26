import TwistCompatibility.Genus2.MumfordV6.Rescale

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {k a e b s : ℚ_[p]} {i : Fin 5}

def band (r : Fin 5 → ℚ_[p]) (i : Fin 5) : Finset ℤ :=
  (levels r i).biUnion fun d => Finset.Icc (2*d) (2*d+4)

def short (r : Fin 5 → ℚ_[p]) : Finset (ℚ_[p] × ℚ_[p]) :=
  Finset.univ.biUnion fun i => (band r i).biUnion fun n =>
    (Finset.univ : Finset (ZMod p × ZMod p)).image fun uv =>
      (r i + digit p (n/2) uv.1,digit p n uv.2)

theorem band_card (r : Fin 5 → ℚ_[p]) (i : Fin 5) : (band r i).card ≤ 20 := by
  have hc : (levels r i).card ≤ 4 := Finset.card_image_le.trans (by simp)
  unfold band
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 5 ?_).trans ?_)
  · intro x _
    rw [Int.card_Icc]
    omega
  rw [smul_eq_mul]
  omega

theorem short_card (r : Fin 5 → ℚ_[p]) : (short r).card ≤ 100*p^2 := by
  unfold short
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (20*p^2) ?_).trans ?_)
  · intro i _
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (p^2) ?_).trans ?_)
    · intro n _
      exact Finset.card_image_le.trans (by simp [ZMod.card,pow_two])
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (band_card _ _)
  rw [smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring_nf
  exact le_rfl

theorem short_mem (i : Fin 5) (u v : ZMod p) {n : ℤ} (h : n ∈ band r i) :
    (r i+digit p (n/2) u,digit p n v) ∈ short r := by
  rw [short,Finset.mem_biUnion]
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨n,h,?_⟩
  rw [Finset.mem_image]
  exact ⟨(u,v),Finset.mem_univ _,rfl⟩

theorem short_depth {n : ℤ} (h : ∃ m ∈ levels r i, 2*m ≤ n)
    (hn : n ∉ band r i) :
    ∃ d : ℤ, n+4*d ∈ band r i ∧ n+4*d ≤ n ∧
      ∀ m ∈ levels r i, (2*m < n+4*d ∧ 2*m < n) ∨ (n+4*d < 2*m ∧ n < 2*m) := by
  let S := (levels r i).filter fun m => 2*m ≤ n
  obtain ⟨m,hm,hm'⟩ := h
  obtain ⟨a,ha,ht⟩ := Finset.exists_max_image S id ⟨m,Finset.mem_filter.mpr ⟨hm,hm'⟩⟩
  obtain ⟨hx,hy⟩ := Finset.mem_filter.mp ha
  have hl : 2*a+4 < n := lt_of_not_ge fun hle =>
    hn (Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_Icc.mpr ⟨hy,hle⟩⟩)
  let d := -((n-2*a-1)/4)
  have he : 2*a < n+4*d ∧ n+4*d ≤ 2*a+4 := by unfold d; omega
  refine ⟨d,Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_Icc.mpr ⟨he.1.le,he.2⟩⟩,by omega,?_⟩
  intro j hj
  by_cases hj' : 2*j ≤ n
  · have hb : j ≤ a := ht j (Finset.mem_filter.mpr ⟨hj,hj'⟩)
    exact .inl (by omega)
  exact .inr (by omega)

/-- Move open edges by square homotheties around one root. Four consecutive
depths suffice because the radicand scales by a fourth power. -/
theorem shorten (hp : p ≠ 2) (hr : Function.Injective r) (he : e ≠ 0) (hk : ¬ IsSquare k)
    (h : ∃ v, Reduced r e (poly a k) v) (hb : ‖a-r i‖^2 ≤ ‖k‖)
    (hl : ∃ m ∈ levels r i, 2*m ≤ k.valuation) :
    ∃ b t : ℚ_[p], ¬IsSquare t ∧ (∃ v, Reduced r e (poly b t) v) ∧
      descent r e (poly b t) = descent r e (poly a k) ∧
      ‖b-r i‖^2 ≤ ‖t‖ ∧ t.valuation ∈ band r i := by
  by_cases hn : k.valuation ∈ band r i
  · exact ⟨a,k,hk,h,rfl,hb,hn⟩
  obtain ⟨d,hd,_,hw⟩ := short_depth hl hn
  let s := (p : ℚ_[p])^d
  let t := k*(s^2)^2
  have hs : s ≠ 0 := zpow_ne_zero d prime_ne
  have ht : t ≠ 0 := mul_ne_zero (center hk) (pow_ne_zero _ (pow_ne_zero _ hs))
  have hns : ¬IsSquare t := by
    intro hg
    apply hk
    rw [square_iff hp (center hk),← cl_square ht hg]
    exact ((Elliptic.Odd.same_class hp ht (center hk)).mpr ⟨_,pow_ne_zero 2 hs,rfl⟩).symm
  have hv : t.valuation = k.valuation+4*d := by
    unfold t
    rw [Padic.valuation_mul (center hk)
      (pow_ne_zero _ (pow_ne_zero _ hs)),Padic.valuation_pow,Padic.valuation_pow]
    unfold s
    rw [Padic.valuation_zpow,Padic.valuation_p]
    omega
  have hg (j : Fin 5) : (‖r i-r j‖^2 < ‖k‖ ∧ ‖r i-r j‖^2 < ‖t‖) ∨
      (‖k‖ < ‖r i-r j‖^2 ∧ ‖t‖ < ‖r i-r j‖^2) := by
    by_cases h' : j = i
    · subst j
      exact .inl (by simp [norm_pos_iff,center hk,ht])
    have hs' := pow_ne_zero 2 (sub_ne_zero.mpr (hr.ne h'))
    rw [norm_sub_rev,← norm_pow]
    rcases hw _ (in_levels r h') with ha|ha
    · exact .inr ⟨valuation_order hs' (center hk) (by rw [Padic.valuation_pow]; omega),
        valuation_order hs' ht (by rw [Padic.valuation_pow]; omega)⟩
    exact .inl ⟨valuation_order (center hk) hs' (by rw [Padic.valuation_pow]; omega),
      valuation_order ht hs' (by rw [Padic.valuation_pow]; omega)⟩
  obtain ⟨hz,heq⟩ := rescale hp he hk h (r i) hb hs hg
  refine ⟨_,t,hns,hz,heq,?_,by rw [hv]; exact hd⟩
  unfold t
  rw [add_sub_cancel_left,norm_mul,norm_mul,mul_pow,norm_pow (s^2),mul_comm (‖s^2‖^2)]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end TwistCompatibility.Genus2.MumfordV6.Quadratic
