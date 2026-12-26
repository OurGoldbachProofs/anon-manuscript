import AlgebraicLifting.MinkowskiExist.Compact

/-! Recentring an optimizer and restoring the normalization by dilation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Uniqueness Supports
variable {n : ℕ} {ρ : Type} [Fintype ρ] {u : ρ → V n} {a h k : ρ → ℝ}

theorem interior_of_positive {L : ρ → U n} (hh : ∀ i, 0 < h i) :
    (interior (region L h)).Nonempty := by
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  change ∀ᶠ x in 𝓝 (0 : V n), ∀ i, L i x ≤ h i
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(L i).continuous_of_finiteDimensional.continuousAt.eventually
    (gt_mem_nhds (by rw [map_zero]; exact hh i : L i 0 < h i))] with x hx
  exact le_of_lt hx

theorem interior_of_volume {m : ℕ} {P : Set (Fin m → ℝ)} (hc : IsCompact P) (hv : Convex ℝ P)
    (hp : 0 < volume.real P) : (interior P).Nonempty := by
  by_contra he
  have hz := hv.addHaar_frontier volume
  rw [hc.isClosed.frontier_eq,Set.not_nonempty_iff_eq_empty.mp he,Set.sdiff_empty] at hz
  rw [measureReal_def,hz,ENNReal.toReal_zero] at hp
  exact hp.false

theorem Data.strict (p : Data u a) {x : V n}
    (hx : x ∈ interior (region (normals u) h)) (i : ρ) :
    normals u i x < h i := by
  have hc : Tendsto (fun t : ℝ => x + t • u i) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x + t • u i) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,ht'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    self_mem_nhdsWithin).exists
  have hi := ht i
  rw [map_add,map_smul,show normals u i (u i) = 1 from p.unit i,smul_eq_mul,mul_one] at hi
  exact lt_of_lt_of_le (lt_add_of_pos_right _ ht') hi

abbrev vol (u : ρ → V n) (h : ρ → ℝ) := volume.real (region (normals u) h)

structure Optimum (u : ρ → V n) (a h : ρ → ℝ) : Prop where
  positive : ∀ i, 0 < h i
  norm : cost a h = 1
  full : 0 < vol u h
  maximum : ∀ k ∈ feasible a, vol u k ≤ vol u h

theorem cost_smul (a k : ρ → ℝ) (t : ℝ) : cost a (t • k) = t * cost a k := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem Data.optimize (p : Data u a) : ∃ h, Optimum u a h := by
  have := p.nonempty
  have hc : 0 < cost a 1 :=
    sum_pos (fun i _ => by simpa using p.pos i) univ_nonempty
  let k : ρ → ℝ := (cost a 1)⁻¹ • (1 : ρ → ℝ)
  have hk (i) : 0 < k i := by simp [k,hc]
  have hf : k ∈ feasible a := ⟨fun i => (hk i).le,by rw [cost_smul,inv_mul_cancel₀ hc.ne']⟩
  obtain ⟨h,hh,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨_,hf⟩ p.feasible_compact p.volume_upper
  have hp : 0 < vol u h := lt_of_lt_of_le (ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ (interior_of_positive hk)).ne'
      (p.compact k).measure_ne_top) (hm hf)
  obtain ⟨x,hx⟩ := interior_of_volume (p.compact h) (region_convex _ _) hp
  have e : vol u (shift (normals u) h x) = vol u h := by
    unfold vol
    rw [shift_region,translate_volume]
  exact ⟨_,fun i => sub_pos.mpr (p.strict hx i),(p.shift_cost _ _).trans hh.2,
    hp.trans_eq e.symm,fun _ hk' => (hm hk').trans_eq e.symm⟩

theorem Optimum.bound (q : Optimum u a h) (hk : 0 ≤ k) (hc : 0 < cost a k) :
    vol u k ≤ cost a k ^ (n+1) * vol u h := by
  have ht : 0 < (cost a k)⁻¹ := inv_pos.mpr hc
  have hm := q.maximum ((cost a k)⁻¹ • k) ⟨fun i => mul_nonneg ht.le (hk i), by
    rw [cost_smul,inv_mul_cancel₀ hc.ne']⟩
  unfold vol at hm
  rw [region_scale _ _ ht,volume_dilate _ ht.le,Fintype.card_fin,inv_pow,
    inv_mul_le_iff₀ (pow_pos hc _)] at hm
  exact hm

end AlgebraicLifting.MinkowskiExist
