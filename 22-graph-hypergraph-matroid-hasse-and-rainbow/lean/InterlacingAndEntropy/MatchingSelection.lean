module
public import InterlacingAndEntropy.MatchingAngles

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real


def RealSplit (p : ℂ[X]) := ∀ z : ℂ, p.IsRoot z → z.im = 0

def Cap (p : ℂ[X]) (x : ℝ) := ∀ z : ℂ, p.IsRoot z → z.re ≤ x

def Compatible (p q : ℂ[X]) := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
  ∀ z : ℂ, 0 < z.im → (a : ℂ) * p.eval z + b * q.eval z ≠ 0

variable {p q : ℂ[X]} {x : ℝ}

theorem RealSplit.roots (hr : RealSplit p) (hm : p.Monic) : ∀ r ∈ p.roots, r.im = 0 :=
  fun r h => hr r ((mem_roots hm.ne_zero).mp h)

theorem RealSplit.upper_ne (hr : RealSplit p) (z : ℂ) (hz : 0 < z.im) : p.eval z ≠ 0 :=
  fun h => hz.ne' (hr z (IsRoot.def.mpr h))

theorem Compatible.no_opposite (h : Compatible p q) (hp : p.Monic) (hq : q.Monic)
    (hr : RealSplit p) (x : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    angles p.roots x t - angles q.roots x t ≠ π := by
  let z := point x t
  have hw : 0 < z.im := by simpa [z,point] using div_pos (sub_pos.mpr ht') ht
  let s := ‖q.eval z‖ + ‖p.eval z‖
  have hs : 0 < s := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr (hr.upper_ne z hw))
  intro he
  apply h (‖q.eval z‖ / s) (‖p.eval z‖ / s) (by positivity) (by positivity)
    (by rw [← add_div]; exact div_self hs.ne') z hw
  have hp' := angles_eval hp x ht
  rw [sub_eq_iff_eq_add.mp he,ofReal_add,add_mul,exp_add,exp_pi_mul_I] at hp'
  have hq' := angles_eval hq x ht
  change (↑‖p.eval z‖ : ℂ) * (-1 * exp (↑(angles q.roots x t) * I)) = p.eval z at hp'
  change (↑‖q.eval z‖ : ℂ) * exp (↑(angles q.roots x t) * I) = q.eval z at hq'
  rw [ofReal_div,ofReal_div]
  conv_lhs =>
    lhs
    rhs
    rw [← hp']
  conv_lhs =>
    rhs
    rhs
    rw [← hq']
  ring

/-- A convex segment with no upper half-plane zero gives an interlacing
constraint at every real cut. No simplicity assumption on roots is needed. -/
theorem Compatible.above_le (h : Compatible p q) (hp : p.Monic) (hq : q.Monic)
    (hr : RealSplit p) (hs : RealSplit q) (hd : p.natDegree = q.natDegree) (x : ℝ) :
    above p.roots x ≤ above q.roots x + 1 := by
  have hp' := hr.roots hp
  have hq' := hs.roots hq
  obtain ⟨y,hxy,hy⟩ := next_gap (p.roots + q.roots) x
  obtain ⟨hp₁,hp₂⟩ := gap_eq (M := p.roots) hxy (fun r h => hy r (Multiset.mem_add.mpr (.inl h)))
  obtain ⟨hq₁,hq₂⟩ := gap_eq (M := q.roots) hxy (fun r h => hy r (Multiset.mem_add.mpr (.inr h)))
  rw [hp₁,hq₁]
  let f := fun t => angles p.roots y t - angles q.roots y t
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    (angles_continuous _ hp' hp₂).sub (angles_continuous _ hq' hq₂)
  have hz : f 0 = 0 := by
    dsimp [f]
    rw [angles_zero,angles_zero,← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots,hd,sub_self]
  have ho : f 1 = (above p.roots y : ℝ) * π - (above q.roots y : ℝ) * π := by
    dsimp [f]
    rw [angles_one _ hp',angles_one _ hq']
  have hπ := Real.pi_pos
  by_contra! hh
  have hn : π < f 1 := by
    have ht : (above q.roots y : ℝ)+1 < (above p.roots y : ℝ) := by exact_mod_cast hh
    nlinarith [mul_lt_mul_of_pos_right ht hπ]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc (show π ∈ Set.Icc (f 0) (f 1)
    from ⟨by linarith,hn.le⟩)
  have h₀ : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h] at he; linarith)
  have h₁ : t < 1 := ht.2.lt_of_ne (by intro h; rw [h] at he; linarith)
  exact h.no_opposite hp hq hr y h₀ h₁ he

theorem cap_iff (hm : p.Monic) : Cap p x ↔ above p.roots x = 0 := by
  simp [Cap,above, Multiset.card_eq_zero, Multiset.filter_eq_nil, mem_roots hm.ne_zero]

theorem endpoint (hm : p.Monic) (hr : RealSplit p) (y : ℝ) :
    (↑‖p.eval (y:ℂ)‖ : ℂ) * exp (↑((above p.roots y : ℝ) * π) * I) =
      p.eval (y:ℂ) := by
  have h := angles_eval hm y zero_lt_one
  rw [angles_one _ (hr.roots hm)] at h
  simpa [point] using h

theorem Cap.pos (hc : Cap p x) (hm : p.Monic) (hr : RealSplit p)
    {y : ℝ} (hy : x < y) : 0 < (p.eval (y:ℂ)).re := by
  have hn : p.eval (y:ℂ) ≠ 0 := fun h => hy.not_ge (hc _ (IsRoot.def.mpr h))
  have hcy : Cap p y := fun r h => (hc r h).trans hy.le
  have he := endpoint hm hr y
  rw [(cap_iff hm).mp hcy] at he
  have ht := congrArg Complex.re he
  simp at ht
  exact (norm_pos_iff.mpr hn).trans_eq ht

theorem nonpos_of_one (hm : p.Monic) (hr : RealSplit p)
    (h : above p.roots x = 1) : (p.eval (x:ℂ)).re ≤ 0 := by
  have he := endpoint hm hr x
  rw [h] at he
  have ht := congrArg Complex.re he
  simp [exp_pi_mul_I] at ht
  exact ht.symm.trans_le (neg_nonpos.mpr (norm_nonneg _))

open Finset
variable {I : Type} [Fintype I]

/-- Selection for an arbitrary nonnegative mixture. The selected member
has positive weight. Compatibility need only hold on segments from each
member to the mixture. The cap may coincide with a multiple root. -/
theorem select (P : I → ℂ[X]) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, (P i).Monic) (hr : ∀ i, RealSplit (P i))
    (hq : q.Monic) (hs : RealSplit q) (hd : ∀ i, (P i).natDegree = q.natDegree)
    (hc : ∀ i, Compatible (P i) q)
    (hm : ∀ z : ℂ, q.eval z = ∑ i, (w i : ℂ) * (P i).eval z)
    (hcap : Cap q x) : ∃ i, 0 < w i ∧ Cap (P i) x := by
  obtain ⟨y,hxy,hy⟩ := next_gap (∑ i, (P i).roots) x
  by_contra! h
  have hn : (q.eval (y:ℂ)).re ≤ 0 := by
    rw [hm, Complex.re_sum]
    apply sum_nonpos
    intro i _
    simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    rcases (hw i).eq_or_lt with hi|hi
    · simp [← hi]
    apply mul_nonpos_of_nonneg_of_nonpos (hw i)
    apply nonpos_of_one (hp i) (hr i)
    have he := (gap_eq (M := (P i).roots) hxy (fun r hr' => hy r <|
      Multiset.mem_sum.mpr ⟨i,mem_univ _,hr'⟩)).1
    rw [← he]
    have hl := (hc i).above_le (hp i) hq (hr i) hs (hd i) x
    rw [(cap_iff hq).mp hcap] at hl
    have hg := mt (cap_iff (x := x) (hp i)).mpr (h i hi)
    omega
  exact (hcap.pos hq hs hxy).not_ge hn

/-- Binary split. Only the segment between the two children needs to be
tested. Every point on that segment has the same monic leading term. -/
theorem choose_child {f : Bool → ℂ[X]} (hm : ∀ i, (f i).Monic)
    (hr : ∀ i, RealSplit (f i)) (hd : ∀ i, (f i).natDegree = q.natDegree)
    (hq : q.Monic) (hs : RealSplit q) (hc : Compatible (f false) (f true))
    (he : ∀ z : ℂ, q.eval z = ((f false).eval z + (f true).eval z) / 2)
    (hcap : Cap q x) : ∃ i, Cap (f i) x := by
  suffices hb : ∀ i, Compatible (f i) q by
    obtain ⟨i,_,hi⟩ := select f (fun _ => 1/2) (fun _ => by norm_num) hm hr hq hs hd hb
      (fun z => by rw [he]; simp; ring) hcap
    exact ⟨i,hi⟩
  intro i a b ha hb hab z hz
  rw [he]
  cases i
  · convert hc (a + b/2) (b/2) (by positivity) (by positivity) (by linarith) z hz using 1
    push_cast
    ring
  · convert hc (b/2) (a + b/2) (by positivity) (by positivity) (by linarith) z hz using 1
    push_cast
    ring
end InterlacingAndEntropy.Matching
