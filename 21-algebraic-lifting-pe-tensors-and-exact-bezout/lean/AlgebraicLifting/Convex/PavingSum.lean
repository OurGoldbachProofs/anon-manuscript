import AlgebraicLifting.Convex.PavingCover

/-! Hadwiger–Ohmann induction on successive cuts, uniformly in dimension. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]

variable {P Q R : Set (ι → ℝ)} {a b : ℝ}

def Estimate (a b : ℝ) (P Q : Set (ι → ℝ)) : Prop :=
  volume.real P ^ a * volume.real Q ^ b ≤
    (a ^ a * b ^ b) ^ Fintype.card ι * volume.real (P + Q)

theorem Estimate.flip (h : Estimate a b P Q) : Estimate b a Q P := by
  unfold Estimate at *
  rwa [mul_comm (volume.real Q ^ b),mul_comm (b ^ b),add_comm]

theorem Estimate.zero (ha : 0 < a) (hb : 0 < b) (h : volume.real P = 0) :
    Estimate a b P Q := by
  unfold Estimate
  rw [h,Real.zero_rpow ha.ne',zero_mul]
  positivity

omit [Fintype ι] in
theorem add_box (u v w z : ι → ℝ) (hu : u ≤ v) (hw : w ≤ z) :
    Icc u v + Icc w z = Icc (u+w) (v+z) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
  intro x hx
  have H (i : ι) : ∃ y ∈ Icc (u i) (v i), ∃ r ∈ Icc (w i) (z i), y + r = x i := by
    apply Set.mem_add.mp
    rw [Set.Icc_add_Icc (hu i) (hw i)]
    exact ⟨hx.1 i,hx.2 i⟩
  choose y hy r hr he using H
  exact ⟨y,⟨fun i => (hy i).1,fun i => (hy i).2⟩,r,
    ⟨fun i => (hr i).1,fun i => (hr i).2⟩,funext he⟩

theorem side_estimate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ a * v ^ b ≤ (a ^ a * b ^ b) * (u+v) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (div_nonneg hu ha.le) (div_nonneg hv hb.le) hab
  rw [Real.div_rpow hu ha.le,Real.div_rpow hv hb.le,div_mul_div_comm,
    mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne'] at h
  rw [mul_comm (a ^ a * b ^ b)]
  exact (div_le_iff₀ (by positivity)).mp h

theorem Estimate.box (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (u v w z : ι → ℝ) :
    Estimate a b (Icc u v) (Icc w z) := by
  by_cases hu : u ≤ v
  case neg => exact Estimate.zero ha hb (by simp [Icc_eq_empty hu])
  by_cases hw : w ≤ z
  case neg => exact (Estimate.zero hb ha (by simp [Icc_eq_empty hw])).flip
  unfold Estimate
  rw [add_box u v w z hu hw,Measure.real,Measure.real,Measure.real,
    Real.volume_Icc_pi_toReal hu,Real.volume_Icc_pi_toReal hw,
    Real.volume_Icc_pi_toReal (add_le_add hu hw),
    ← Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (hu i)),
    ← Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (hw i)),
    ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hu i)) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (hw i)) _)
  intro i _
  simp only [Pi.add_apply, add_sub_add_comm]
  exact side_estimate ha hb hab (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr (hw i))

theorem share (hab : a+b=1) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (t*x)^a * (t*y)^b = t * (x^a * y^b) := by
  rw [Real.mul_rpow ht hx,Real.mul_rpow ht hy,mul_mul_mul_comm,
    ← Real.rpow_add' ht (by linarith),hab,Real.rpow_one]

theorem Estimate.join (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (p : Paved P) (q : Paved Q) (r : Paved R)
    (i : ι) (c : ℝ) (l : ∀ x ∈ P, x i ≤ c) (u : ∀ x ∈ Q, c ≤ x i)
    (h : ∀ t : ℝ, Estimate a b P (R ∩ {x | x i ≤ t}))
    (k : ∀ t : ℝ, Estimate a b Q (R ∩ {x | t ≤ x i})) :
    Estimate a b (P ∪ Q) R := by
  rcases (measureReal_nonneg (μ := volume) (s := P ∪ Q)).eq_or_lt with he|he
  · exact Estimate.zero ha hb he.symm
  let d := volume.real P / volume.real (P ∪ Q)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one he).mpr
    (measureReal_mono subset_union_left (p.compact.union q.compact).measure_ne_top)
  obtain ⟨S,T,t,s,z,e,ls,ut,ev,es,et⟩ := r.cut i (mul_nonneg hd measureReal_nonneg)
    (mul_le_of_le_one_left measureReal_nonneg hd')
  have H := h t
  have K := k t
  rw [← es] at H
  rw [← et] at K
  have eu : volume.real T = (1-d)*volume.real R := by
    have h' := split_volume s.compact z.compact i t ls ut
    rw [e,ev] at h'
    linarith only [h']
  have ep : volume.real P = d*volume.real (P ∪ Q) := (div_mul_cancel₀ _ he.ne').symm
  have eq : volume.real Q = (1-d)*volume.real (P ∪ Q) := by
    linarith only [ep,split_volume p.compact q.compact i c l u]
  have hv : volume.real (P+S) + volume.real (Q+T) ≤ volume.real ((P ∪ Q) + R) := by
    rw [← split_volume (p.compact.add s.compact) (q.compact.add z.compact) i (c+t)
      (by rintro _ ⟨x,hx,y,hy,rfl⟩; exact add_le_add (l x hx) (ls y hy))
      (by rintro _ ⟨x,hx,y,hy,rfl⟩; exact add_le_add (u x hx) (ut y hy))]
    apply measureReal_mono _ ((p.compact.union q.compact).add r.compact).measure_ne_top
    rw [← e]
    exact union_subset (add_subset_add subset_union_left subset_union_left)
      (add_subset_add subset_union_right subset_union_right)
  unfold Estimate at *
  rw [ep,ev,share hab measureReal_nonneg measureReal_nonneg hd] at H
  rw [eq,eu,share hab measureReal_nonneg measureReal_nonneg (sub_nonneg.mpr hd')] at K
  have B := add_le_add H K
  rw [← add_mul,show d+(1-d)=1 by ring,one_mul,← mul_add] at B
  exact B.trans (mul_le_mul_of_nonneg_left hv (by positivity))

theorem Paved.box_estimate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (p : Paved P) (w z : ι → ℝ) : Estimate a b P (Icc w z) := by
  classical
  induction p generalizing w z with
  | empty => exact Estimate.zero ha hb (by simp)
  | box u v => exact Estimate.box ha hb hab u v w z
  | join i c l u p q ih ik =>
    apply Estimate.join ha hb hab p q (.box w z) i c l u
    · intro t; rw [lower_box]; exact ih _ _
    intro t; rw [upper_box]; exact ik _ _

theorem Paved.estimate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (p : Paved P) (q : Paved Q) : Estimate a b P Q := by
  classical
  induction p generalizing Q with
  | empty => exact Estimate.zero ha hb (by simp)
  | box u v => exact (q.box_estimate hb ha ((add_comm b a).trans hab) u v).flip
  | join i c l u p r ih ik =>
    apply Estimate.join ha hb hab p r q i c l u
    · intro t; apply ih; apply q.clip; intro x y; rw [lower_box]; exact .box _ _
    intro t; apply ik; apply q.clip; intro x y; rw [upper_box]; exact .box _ _

end AlgebraicLifting.Convex
