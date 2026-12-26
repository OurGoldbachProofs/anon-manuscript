import AlgebraicLifting.Ehrhart.BMQuantiles

/-! The two inverse distribution functions differ by a constant. Discrete telescoping avoids differentiating their inverses. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Ehrhart
namespace Brunn
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]
variable {P Q : Set (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] ℝ}

variable {u v : ℝ → ℝ} {x y : ℝ}

def Matched (u v : ℝ → ℝ) : Prop :=
  ∀ ⦃x t y⦄, x ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 →
    x + y = 2*t → u t + v t ≤ u x + v y

/-- Compare adjacent increments on a uniform mesh, shifting by just one step. -/
theorem mesh (hm : Matched u v) (x d : ℝ) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n + 1 → x + i*d ∈ Ioo (0:ℝ) 1) :
    u (x + n*d) - u x ≤ v (x + n*d + d) - v (x+d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hs := hm (h n (by omega)) (h (n+1) (by omega)) (h (n+2) (by omega)) (by push_cast; ring)
    have he : x + ((n.succ:ℕ):ℝ)*d = x + n*d + d := by push_cast; ring
    have he' : x + ((n+2:ℕ):ℝ)*d = x + n*d + d + d := by push_cast; ring
    rw [he',he] at hs
    rw [he]
    linarith only [hi,hs]

theorem small_step (hxy : x < y) {r : ℝ} (hyr : y < r) :
    ∃ (n : ℕ) (d : ℝ), 0 < d ∧ x + n*d = y ∧ y+d < r := by
  have hx := sub_pos.mpr hxy
  have hy := sub_pos.mpr hyr
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/(r-y))
  have hn₀ := lt_trans (div_pos hx hy) hn
  refine ⟨n,(y-x)/n,div_pos hx hn₀,?_,?_⟩
  · rw [mul_div_cancel₀ _ hn₀.ne']
    ring
  have hd : (y-x)/n < r-y := by
    rw [div_lt_iff₀ hn₀,mul_comm]
    exact (div_lt_iff₀ hy).mp hn
  linarith

variable [Nonempty ι]

theorem increments_le (q : IsCompact Q) (cq : Convex ℝ Q) (hq : volume.real Q = 1)
    (hv : Quantile L Q v) (hm : Matched u v)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) :
    u y - u x ≤ v y - v x := by
  rcases hxy.eq_or_lt with e|h
  · simp [e]
  by_contra! he
  obtain ⟨s,hs,hs'⟩ := exists_between (show v y < u y - u x + v x by linarith)
  obtain ⟨r,hr,hr'⟩ := hv.move q cq hq hy hs
  obtain ⟨n,d,hd,hn,hd'⟩ := small_step h hr.1
  have hi (i : ℕ) (h : i ≤ n + 1) : x + i*d ∈ Ioo (0:ℝ) 1 := by
    refine ⟨add_pos_of_pos_of_nonneg hx.1 (mul_nonneg (Nat.cast_nonneg i) hd.le),?_⟩
    have ha := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd.le
    push_cast at ha
    linarith only [ha,hn,hd',hr.2]
  have ht := mesh hm x d n hi
  rw [hn] at ht
  have hxd : x+d ∈ Ioo (0:ℝ) 1 := by simpa using hi 1 (by omega)
  have hyd : y+d ∈ Ioo (0:ℝ) 1 := ⟨add_pos hy.1 hd,hd'.trans hr.2⟩
  have h' := hv.monotone q hx hxd (le_add_of_nonneg_right hd.le)
  have h'' := hv.monotone q hyd (show r ∈ Ioo (0:ℝ) 1 from ⟨hy.1.trans hr.1,hr.2⟩) hd'.le
  linarith only [ht,h',h'',hs',hr']

theorem increments (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P) (cq : Convex ℝ Q)
    (hL : L ≠ 0) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hs : radius (P + Q) = 2) (hu : Quantile L P u) (hv : Quantile L Q v)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) :
    u y - u x = v y - v x := by
  apply le_antisymm
  · exact increments_le q cq hq hv (fun _ _ _ => midpoint p q cp cq hL hp hq hs hu hv) hx hy hxy
  rw [add_comm] at hs
  exact increments_le p cp hp hu (fun _ _ _ => midpoint q p cq cp hL hq hp hs hv hu) hx hy hxy

theorem quantile_translate (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hL : L ≠ 0) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hs : radius (P + Q) = 2) (hu : Quantile L P u) (hv : Quantile L Q v) :
    ∃ c, ∀ x ∈ Ioo (0:ℝ) 1, v x = u x + c := by
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  refine ⟨v (1/2) - u (1/2),fun t ht => ?_⟩
  rcases le_total t (1/2) with h|h
  · linarith only [increments p q cp cq hL hp hq hs hu hv ht hh h]
  linarith only [increments p q cp cq hL hp hq hs hu hv hh ht h]

theorem power_ext (ι : Type) [Fintype ι] [Nonempty ι] {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, t ^ Fintype.card ι ≤ a → t ^ Fintype.card ι ≤ b) : a ≤ b := by
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := exists_between he
  let t := r ^ (Fintype.card ι : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (hb.trans_lt hr) _
  have hp : t ^ Fintype.card ι = r :=
    Real.rpow_inv_natCast_pow (hb.trans hr.le) Fintype.card_ne_zero
  have ht' : t < 1 := by
    rw [← pow_lt_pow_iff_left₀ ht.le zero_le_one (Fintype.card_ne_zero (α := ι)),hp,one_pow]
    exact hr'.trans_le ha
  exact hr.not_ge (hp.symm.le.trans (h t ⟨ht,ht'⟩ (hp.le.trans hr'.le)))

theorem mass_translate (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P) (cq : Convex ℝ Q)
    (hL : L ≠ 0) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hs : radius (P + Q) = 2) :
    ∃ c, ∀ s, mass L P s = mass L Q (s+c) := by
  obtain ⟨u,hu⟩ := exists_quantile p hL hp
  obtain ⟨v,hv⟩ := exists_quantile q hL hq
  obtain ⟨c,hc⟩ := quantile_translate p q cp cq hL hp hq hs hu hv
  refine ⟨c,fun s => ?_⟩
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      t ^ Fintype.card ι ≤ mass L P s ↔ t ^ Fintype.card ι ≤ mass L Q (s+c) := by
    rw [← hu.le_iff p cp hp ht,← hv.le_iff q cq hq ht,hc t ht,add_le_add_iff_right]
  exact le_antisymm
    (power_ext ι ((mass_le p L s).trans_eq hp) measureReal_nonneg (fun t ht => (he t ht).mp))
    (power_ext ι ((mass_le q L (s+c)).trans_eq hq) measureReal_nonneg (fun t ht => (he t ht).mpr))

end Brunn
end AlgebraicLifting.Ehrhart
