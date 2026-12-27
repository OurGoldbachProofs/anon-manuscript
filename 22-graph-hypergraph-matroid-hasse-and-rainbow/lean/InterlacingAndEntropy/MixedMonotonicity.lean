module
public import InterlacingAndEntropy.MixedBarrier
public import Mathlib.Analysis.Convex.Deriv

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Matching Filter Topology
open scoped ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V]
variable {l : List (Matrix V V ℂ)} {M A B : Matrix V V ℂ}

theorem Clear.add (hc : Clear l M) (ha : A.PosSemidef) : Clear l (M + A) := by
  intro Y hy
  rw [add_assoc]
  exact hc _ (ha.add hy)

theorem Clear.phi_pd (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (hb : B.PosDef) : 0 ≤ phi l M B := by
  obtain ⟨p,hp,hmon,_,hr⟩ := normalize hl hm hb
  have hneg := hc.left hp hr hb
  have he : p.eval ((0:ℝ):ℂ) ≠ 0 := by
    rw [Complex.ofReal_zero]
    intro h
    exact (lt_irrefl 0) (hneg _ h)
  have hd := log_derivative hmon hr 0 he
  rw [Complex.ofReal_zero, hp.slope_zero hb] at hd
  exact (potential_nonneg (fun z hz => hneg z ((Polynomial.mem_roots hmon.ne_zero).mp hz))).trans hd.ge

theorem Clear.phi_nonneg (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (hb : B.PosSemidef) : 0 ≤ phi l M B := by
  have h : Continuous (fun s : ℝ => phi l M (bump s B)) := by
    simp only [phi, bump, diff_linear (mixed_algebraic l), add_div, mul_div_assoc,
      Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
    fun_prop
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hn : 0 ≤ phi l M (bump 0 B) := by
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (h.tendsto 0))
    filter_upwards [he] with s hs
    apply hc.phi_pd hl hm
    rw [bump, add_comm]
    exact (scale_pd PosDef.one hs).add_posSemidef hb
  simpa [bump] using hn

theorem Clear.phi_diff (hc : Clear l M) (A B : Matrix V V ℂ) :
    DifferentiableAt ℝ (fun x : ℝ => phi l (M + (x:ℂ) • A) B) 0 := by
  have hn : (fun z : ℂ => mixed l (M + z • A)) 0 ≠ 0 := by
    simp only [zero_smul, add_zero]
    intro h
    exact hc.start.ne' (by rw [h, Complex.zero_re])
  have h := (((mixed_algebraic l).d B).diff M A).div ((mixed_algebraic l).diff M A) hn
  rw [← Complex.ofReal_zero] at h
  exact h.hasDerivAt.real_of_complex.differentiableAt

theorem Clear.phi_le_pd (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef) :
    phi l (M + A) B ≤ phi l M B := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c h
  have hp := (hc.phi_nonneg hl hm hb).trans_lt h
  have hd : ((c:ℂ)⁻¹ • B).PosSemidef := by
    rw [← Complex.ofReal_inv]
    exact scale_psd hb (by positivity)
  have hv := (scaled_iff hl hm hc.start hp).mpr h
  have hq := (hc.cross hl hm ha hd hv one_pos).1
  rw [Complex.ofReal_one, one_smul] at hq
  exact ((scaled_iff hl (hm.add ha.isHermitian) (hc _ ha.posSemidef) hp).mp hq).le

/-- The barrier in any positive semidefinite direction decreases under
an arbitrary positive semidefinite increment, including singular ones. -/
theorem Clear.phi_le (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    phi l (M + A) B ≤ phi l M B := by
  have h := ((hc.add ha).phi_diff 1 B).continuousAt
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hn : phi l (M + A + ((0:ℝ):ℂ) • 1) B ≤ phi l M B := by
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) h.tendsto)
    filter_upwards [he] with s hs
    rw [add_assoc, add_comm A]
    exact hc.phi_le_pd hl hm ((scale_pd PosDef.one hs).add_posSemidef ha) hb
  simpa using hn

theorem Clear.phi_antitone (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    AntitoneOn (fun x : ℝ => phi l (M + (x:ℂ) • A) B) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h := scale_psd ha (show 0 ≤ x from hx)
  have he := (hc.add h).phi_le hl (hm.add h.isHermitian) (scale_psd ha (sub_nonneg.mpr hxy)) hb
  simpa only [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel] using he

theorem Clear.phi_deriv_nonpos (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    deriv (fun x : ℝ => phi l (M + (x:ℂ) • A) B) 0 ≤ 0 := by
  apply le_of_tendsto (hc.phi_diff A B).hasDerivAt.tendsto_slope_zero_right
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [he] with s hs
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le)
    (sub_nonpos.mpr (hc.phi_antitone hl hm ha hb (show (0:ℝ) ≤ 0 from le_rfl) hs.le hs.le))

open Polynomial

theorem potential_at {S T : Multiset ℂ} {t : ℝ} (ht : 0 < t)
    (hn : ∀ z ∈ T, z.re < 0) (h : ∀ x, above S x ≤ above T x) :
    potential S t ≤ potential T t := by
  let f := fun z : ℂ => z - t
  have he (M : Multiset ℂ) (x : ℝ) : above (M.map f) x = above M (x + t) := by
    simp only [above, Multiset.filter_map, Multiset.card_map, Function.comp_def, f,
      Complex.sub_re, Complex.ofReal_re, lt_sub_iff_add_lt]
  have hp (M : Multiset ℂ) : potential (M.map f) 0 = potential M t := by
    simp only [potential, Multiset.map_map, Function.comp_def, f, Complex.sub_re,
      Complex.ofReal_re, zero_sub, neg_sub]
  rw [← hp, ← hp T]
  apply potential_le le_rfl
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact sub_neg.mpr ((hn y hy).trans ht)
  · intro x
    rw [he,he]
    exact h _

theorem Clear.tight_cross (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    (hz : 0 < (mixed (B :: l) M).re) {t : ℝ} (ht : 0 < t) :
    phi (B :: l) (M + (t:ℂ) • A) A ≤ 1 / t + phi l (M + (t:ℂ) • A) A := by
  obtain ⟨p,hp,pm,pd,pr⟩ := normalize hl hm ha
  obtain ⟨q,hq,qm,qd,qr⟩ := normalize (List.forall_mem_cons.mpr ⟨hb,hl⟩) hm ha
  have compat := hp.compat hq ha hm hb hl
  have hn := hc.left hp pr ha
  rw [hq.initial ha] at hz
  have hdet := (Complex.pos_iff.mp ha.det_pos).1
  have hqn := (barrier p q pm qm pr qr (qd.trans pd.symm) compat hn
    (pos_of_mul_pos_right hz hdet.le)).1
  have hqt : q.eval (t:ℂ) ≠ 0 := fun h => ht.le.not_gt (hqn _ h)
  have hpt : p.eval (t:ℂ) ≠ 0 := fun h => ht.le.not_gt (hn _ h)
  rw [phi, phi, ← hq.slope ha, ← hp.slope ha, log_derivative qm qr t hqt,
    log_derivative pm pr t hpt]
  have h := compat.above_le qm pm qr pr (qd.trans pd.symm)
  have hn' := fun z hz => hn z ((mem_roots pm.ne_zero).mp hz)
  have hq' := fun z hz => hqn z ((mem_roots qm.ne_zero).mp hz)
  generalize q.roots = S at h hq' ⊢
  by_cases he : S = 0
  · simp only [he,potential,Multiset.map_zero,Multiset.sum_zero]
    apply add_nonneg (by positivity)
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    exact div_nonneg zero_le_one (sub_nonneg.mpr ((hn' z hz).trans ht).le)
  obtain ⟨a,T,rfl,ha'⟩ := peak he
  have hx := hq' a (Multiset.mem_cons_self ..)
  have hw := potential_at ht hn' (drop_peak ha' h)
  simp only [potential, Multiset.map_cons, Multiset.sum_cons]
  exact add_le_add (div_le_div_of_nonneg_left zero_le_one ht (by linarith)) hw

theorem log_line (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian) (ha : A.PosDef)
    {t : ℝ} (ht : 0 < t) (hz : 0 < (mixed l (M + (t:ℂ) • A)).re) :
    HasDerivAt (fun x : ℝ => Real.log (mixed l (M + (x:ℂ) • A)).re)
      (phi l (M + (t:ℂ) • A) A) t := by
  have hs := hm.add (scale_pd ha ht).isHermitian
  rw [phi_ratio hl hs hz]
  obtain ⟨p,hp⟩ := (mixed_algebraic l).slice M A
  rw [diff_on_line _ _ p hp]
  simp_rw [hp] at hz ⊢
  exact (p.hasDerivAt (t:ℂ)).real_of_complex.log hz.ne'

/-- Discarding at most one root makes the log of the ratio divided by t
decreasing. This avoids assuming any simplicity of the roots. -/
theorem Clear.log_ratio (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    (hz : 0 < (mixed (B :: l) M).re) :
    AntitoneOn (fun x : ℝ => Real.log (mixed (B :: l) (M + (x:ℂ) • A)).re -
      Real.log (mixed l (M + (x:ℂ) • A)).re - Real.log x) (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :=
    ((log_line (List.forall_mem_cons.mpr ⟨hb,hl⟩) hm ha hx
      (hc.cross hl hm ha hb hz hx).1).sub
      (log_line hl hm ha hx (hc _ (scale_pd ha hx).posSemidef))).sub
        (Real.hasDerivAt_log hx.ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    refine (hd x hp).deriv.trans_le ?_
    have h := hc.tight_cross hl hm ha hb hz hp
    rw [one_div] at h
    linarith

theorem Clear.phi_secant (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    {x y c : ℝ} (hx : 0 < x) (hxy : x < y) (h : phi l M B < c) :
    y * (phi l (M + (x:ℂ) • A) B - c) ≤ x * (phi l (M + (y:ℂ) • A) B - c) := by
  have hp := (hc.phi_nonneg hl hm hb).trans_lt h
  let D := (c:ℂ)⁻¹ • B
  have hd : D.PosSemidef := by
    unfold D
    rw [← Complex.ofReal_inv]
    exact scale_psd hb (by positivity)
  have hv := (scaled_iff hl hm hc.start hp).mpr h
  let f (t : ℝ) := ((mixed (D :: l) (M + (t:ℂ) • A)).re /
      (mixed l (M + (t:ℂ) • A)).re) / t
  have hpos (t : ℝ) (ht : 0 < t) : 0 < f t :=
    div_pos (div_pos (hc.cross hl hm ha hd hv ht).1 (hc _ (scale_pd ha ht).posSemidef)) ht
  have he (t : ℝ) (ht : 0 < t) : Real.log (f t) =
      Real.log (mixed (D :: l) (M + (t:ℂ) • A)).re -
      Real.log (mixed l (M + (t:ℂ) • A)).re - Real.log t := by
    have hq := (hc.cross hl hm ha hd hv ht).1
    have hr := hc _ (scale_pd ha ht).posSemidef
    unfold f
    rw [Real.log_div (div_pos hq hr).ne' ht.ne',
      Real.log_div hq.ne' hr.ne']
  have hy := hx.trans hxy
  have hle : f y ≤ f x := by
    rw [← Real.log_le_log_iff (hpos y hy) (hpos x hx), he _ hy, he _ hx]
    exact hc.log_ratio hl hm ha hd hv hx hy hxy.le
  have hs (t : ℝ) (ht : 0 < t) : f t = ((c - phi l (M + (t:ℂ) • A) B) / c) / t := by
    have hr := hc _ (scale_pd ha ht).posSemidef
    unfold f D
    rw [phi_ratio hl (hm.add (scale_pd ha ht).isHermitian) hr, mixed_cons, step_eq,
      diff_smul (mixed_algebraic l), ← Complex.ofReal_inv, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
  rw [hs _ hy, hs _ hx, div_le_div_iff₀ hy hx] at hle
  field_simp at hle
  linarith

theorem Clear.phi_chord_pd (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosDef) (hb : B.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y * (phi l (M + (x:ℂ) • A) B - phi l M B) ≤
      x * (phi l (M + (y:ℂ) • A) B - phi l M B) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have ht := sub_pos.mpr hxy
  have hw := hc.phi_secant hl hm ha hb hx hxy
    (lt_add_of_pos_right _ (div_pos (half_pos hε) ht))
  have he : (y-x) * (ε/2/(y-x)) = ε/2 := mul_div_cancel₀ _ ht.ne'
  nlinarith only [hw, hε, he]

theorem Clear.phi_chord (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y * (phi l (M + (x:ℂ) • A) B - phi l M B) ≤
      x * (phi l (M + (y:ℂ) • A) B - phi l M B) := by
  have lim (t : ℝ) (ht : 0 < t) :
      Tendsto (fun s : ℝ => phi l (M + (t:ℂ) • bump s A) B)
        (𝓝[>] (0:ℝ)) (𝓝 (phi l (M + (t:ℂ) • A) B)) := by
    have h := ((hc.add (scale_psd ha ht.le)).phi_diff ((t:ℂ) • (1 : Matrix V V ℂ)) B).continuousAt
    have eq (s : ℝ) : M + (t:ℂ) • bump s A =
        M + (t:ℂ) • A + (s:ℂ) • (t:ℂ) • (1 : Matrix V V ℂ) := by
      rw [bump, smul_add, add_assoc, smul_comm (s:ℂ) (t:ℂ)]
    simp_rw [eq]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using h.tendsto
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  apply le_of_tendsto_of_tendsto
    (((lim x hx).sub_const (phi l M B)).const_mul y)
    (((lim y (hx.trans hxy)).sub_const (phi l M B)).const_mul x)
  filter_upwards [he] with s hs
  apply hc.phi_chord_pd hl hm _ hb hx hxy
  rw [bump, add_comm]
  exact (scale_pd PosDef.one hs).add_posSemidef ha

theorem Clear.phi_convex (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => phi l (M + (t:ℂ) • A) B) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx _ hxy hyz
  have h := scale_psd ha (show 0 ≤ x from hx)
  have ht := (hc.add h).phi_chord hl (hm.add h.isHermitian) ha hb
    (sub_pos.mpr hxy) (sub_lt_sub_right hyz x)
  rw [add_assoc M, ← add_smul, ← Complex.ofReal_add, add_sub_cancel,
    add_assoc M, ← add_smul, ← Complex.ofReal_add, add_sub_cancel] at ht
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  linarith only [ht]

theorem Clear.phi_deriv_mono (hc : Clear l M) (hl : ∀ X ∈ l, X.PosSemidef)
    (hm : M.IsHermitian) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    MonotoneOn (deriv (fun t : ℝ => phi l (M + (t:ℂ) • A) B)) (Set.Ici 0) := by
  apply (hc.phi_convex hl hm ha hb).monotoneOn_deriv
  intro t ht
  have hd := ((hc.add (scale_psd ha (show 0 ≤ t from ht))).phi_diff A B)
  have hs := (hasDerivAt_id' t).sub_const t
  have he := hd.hasDerivAt.comp_of_eq t hs (sub_self t).symm
  simpa only [Function.comp_def, add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
    using he.differentiableAt

end InterlacingAndEntropy.Mixed
