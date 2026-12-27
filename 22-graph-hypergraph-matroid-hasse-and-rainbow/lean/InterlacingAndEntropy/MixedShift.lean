module
public import InterlacingAndEntropy.MixedLines

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Polynomial Matching
open scoped ComplexOrder ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V]
variable {l : List (Matrix V V ℂ)} {A M B : Matrix V V ℂ} {t c : ℝ}

def phi (l : List (Matrix V V ℂ)) (M A : Matrix V V ℂ) : ℝ :=
  (diff A (mixed l) M / mixed l M).re

theorem Clear.cross (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    (hz : 0 < (mixed (B :: l) M).re) (ht : 0 < t) :
    0 < (mixed (B :: l) (M + (t:ℂ) • A)).re ∧
      phi (B :: l) (M + (t:ℂ) • A) A < 1 / t + phi l M A := by
  obtain ⟨p,hp,pm,pd,pr⟩ := normalize hl hm ha
  obtain ⟨q,hq,qm,qd,qr⟩ := normalize (List.forall_mem_cons.mpr ⟨hb,hl⟩) hm ha
  rw [hq.initial ha] at hz
  have hdet := (Complex.pos_iff.mp ha.det_pos).1
  obtain ⟨h1,h2⟩ := barrier p q pm qm pr qr (qd.trans pd.symm) (hp.compat hq ha hm hb hl)
    (hc.left hp pr ha) (pos_of_mul_pos_right hz hdet.le)
  have hcap : Cap q 0 := fun z h => (h1 z h).le
  refine ⟨?_, ?_⟩
  · rw [hq.value ha]
    exact mul_pos hdet (hcap.pos qm qr ht)
  · specialize h2 t ht
    rw [hq.slope ha, hp.slope_zero ha] at h2
    exact h2

theorem real_value (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian) : (mixed l M).im = 0 := by
  have h := reflect l hl M
  rw [hm.eq] at h
  have e := congrArg Complex.im h
  simp at e
  linarith

theorem phi_ratio (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian)
    (hz : 0 < (mixed l M).re) (A : Matrix V V ℂ) :
    phi l M A = (diff A (mixed l) M).re / (mixed l M).re := by
  rw [phi, Complex.div_re, Complex.normSq_apply, real_value hl hm]
  simp only [mul_zero, add_zero, zero_div]
  field_simp

theorem step_pos (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian)
    (hz : 0 < (mixed l M).re) (h : phi l M A < 1) : 0 < (mixed (A :: l) M).re := by
  rw [phi_ratio hl hm hz] at h
  rw [mixed_cons, step_eq, Complex.sub_re]
  exact sub_pos.mpr ((div_lt_one hz).mp h)

theorem scaled_iff (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian)
    (hz : 0 < (mixed l M).re) (hc : 0 < c) :
    0 < (mixed (((c:ℂ)⁻¹ • A) :: l) M).re ↔ phi l M A < c := by
  rw [phi_ratio hl hm hz, mixed_cons, step_eq, diff_smul (mixed_algebraic l),
    ← Complex.ofReal_inv, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_pos, inv_mul_lt_iff₀ hc, div_lt_iff₀ hz]

omit [Fintype V] [DecidableEq V] in
theorem scale_pd (ha : A.PosDef) (ht : 0 < t) : ((t:ℂ) • A).PosDef :=
  ha.smul (Complex.pos_iff.mpr ⟨ht,rfl⟩)

omit [Fintype V] [DecidableEq V] in
theorem scale_psd (ha : A.PosSemidef) (ht : 0 ≤ t) : ((t:ℂ) • A).PosSemidef :=
  ha.smul (Complex.nonneg_iff.mpr ⟨ht,rfl⟩)

theorem Clear.advance (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (h : phi l M A < 1) (ht : 0 < t) :
    Clear (A :: l) (M + (t:ℂ) • A) := by
  intro Y hy
  have hd := (scale_pd ha ht).add_posSemidef hy
  have h' := (hc.cross hl hm hd ha.posSemidef (step_pos hl hm hc.start h) one_pos).1
  simpa [add_assoc] using h'

theorem Clear.transfer (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    (ht : 0 < t) (hpos : 0 < c) (hsmall : c < 1) (hdelta : 1 / t + c ≤ 1)
    (hs : phi l M A < c) (hx : phi l M B < c) :
    phi (A :: l) (M + (t:ℂ) • A) B < c := by
  let D := (c:ℂ)⁻¹ • B
  have hd : D.PosSemidef := by
    unfold D
    rw [← Complex.ofReal_inv]
    exact scale_psd hb (by positivity)
  have hm' := hm.add (scale_pd ha ht).isHermitian
  have h' := hc.advance hl hm ha (hs.trans hsmall) ht
  rw [← scaled_iff (List.forall_mem_cons.mpr ⟨ha.posSemidef,hl⟩) hm' h'.start hpos]
  have he : 0 < (mixed (D :: l) M).re := (scaled_iff hl hm hc.start hpos).mpr hx
  obtain ⟨h1,h2⟩ := hc.cross hl hm ha hd he ht
  rw [mixed_cons, mixed_cons, step_comm (mixed_algebraic l)]
  exact step_pos (List.forall_mem_cons.mpr ⟨hd,hl⟩) hm' h1 (by linarith)

theorem growth {p : ℂ[X]} (hp : p.Monic) (hr : RealSplit p)
    (h : ∀ z : ℂ, p.IsRoot z → z.re < 0) (ht : 0 < t) :
    (p.eval 0).re ≤ (p.eval (t:ℂ)).re := by
  have he (x : ℝ) : (p.eval (x:ℂ)).re = (p.roots.map fun z => x - z.re).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
    suffices (p.roots.map fun z => (x:ℂ) - z).prod =
        ((p.roots.map fun z => x - z.re).prod : ℝ) by rw [this, Complex.ofReal_re]
    change _ = Complex.ofRealHom _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sub]
    rw [show (z.re : ℂ) = z from Complex.ext rfl (by simp [hr.roots hp z hz])]
  rw [he, ← Complex.ofReal_zero, he]
  have hh : ∀ z ∈ p.roots, z.re < 0 := fun z hz => h _ ((mem_roots hp.ne_zero).mp hz)
  revert hh
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hs
    have hs' := fun z (hz : z ∈ s) => hs z (Multiset.mem_cons_of_mem hz)
    have ha := hs a (Multiset.mem_cons_self ..)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (by linarith) (ih hs') (Multiset.prod_nonneg (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact sub_nonneg.mpr (hs' z hz).le)) (by linarith)

theorem Clear.gain (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (ht : 0 < t) (hpos : 0 < c) (hsmall : c < 1)
    (hs : phi l M A < c) :
    (1-c) * (mixed l M).re ≤ (mixed (A :: l) (M + (t:ℂ) • A)).re := by
  have h0 := hc ((t:ℂ) • A) (scale_psd ha.posSemidef ht.le)
  have h1 := (hc.cross hl hm ha (B := (c:ℂ)⁻¹ • A)
    (by rw [← Complex.ofReal_inv]; exact scale_psd ha.posSemidef (by positivity))
    ((scaled_iff hl hm hc.start hpos).mpr hs) ht).1
  have hm' := hm.add (scale_pd ha ht).isHermitian
  have h2 := (scaled_iff hl hm' h0 hpos).mp h1
  rw [phi_ratio hl hm' h0] at h2
  have h3 := (div_lt_iff₀ h0).mp h2
  have h4 : (mixed l M).re ≤ (mixed l (M + (t:ℂ) • A)).re := by
    obtain ⟨p, hp, pm, _, pr⟩ := normalize hl hm ha
    rw [hp.initial ha, hp.value ha]
    exact mul_le_mul_of_nonneg_left (growth pm pr (hc.left hp pr ha) ht)
      (Complex.pos_iff.mp ha.det_pos).1.le
  rw [mixed_cons, step_eq, Complex.sub_re]
  linarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hsmall.le)]

end InterlacingAndEntropy.Mixed
