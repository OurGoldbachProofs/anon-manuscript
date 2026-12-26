import AlgebraicLifting.LogConcave.PolarLinear

/-! If a tuple of walls has no common vertex, the sum of its linear
functionals falls short of the sum of the support numbers, even after
slight dilation. Each point then cancels in one direction of the
alternating difference. This includes tuples with repeated indices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Polar

open MeasureTheory Function Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable {D : Chamber n ρ} {h k : ρ → ℝ}
variable {v w : Fin (n+1) → ρ → ℝ}


theorem slack_scaled (hh : h ∈ D.C) (I : Fin (n+1) → ρ)
    (hno : ¬∃ x ∈ (D.K h).extremePoints ℝ, ∀ j, D.L (I j) x = h (I j)) :
    ∃ a : ℝ, 1 < a ∧ ∀ z ∈ D.K (a • h), ∃ j, D.L (I j) z ≤ h (I j) := by
  let u := ∑ j, D.L (I j)
  let H := ∑ j, h (I j)
  obtain ⟨x,hx,hm⟩ := Fan.extreme_max (D.body hh).compact (D.body hh).ne u
  have hne : ∃ j, D.L (I j) x ≠ h (I j) :=
    not_forall.mp (fun he => hno ⟨x,hx,he⟩)
  have hgap : u x < H := by
    obtain ⟨j,hj⟩ := hne
    unfold u H
    rw [LinearMap.sum_apply]
    exact sum_lt_sum (fun i _ => hx.1 (I i)) ⟨j,mem_univ _,lt_of_le_of_ne (hx.1 _) hj⟩
  have hc : Continuous (fun a : ℝ => a * u x) := by fun_prop
  have ha : ∀ᶠ a in 𝓝[>] (1:ℝ), a * u x < H :=
    (hc.continuousAt.eventually (gt_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,ha'⟩ := (ha.and self_mem_nhdsWithin).exists
  refine ⟨a,ha',?_⟩
  intro z hz
  have hap : 0 < a := zero_lt_one.trans ha'
  change z ∈ region D.L _ at hz
  rw [D.scale_eq hh hap] at hz
  obtain ⟨w,hw,rfl⟩ := Set.mem_smul_set.mp hz
  by_contra! hall
  have hle : H ≤ u (a • w) := by
    unfold u H
    rw [LinearMap.sum_apply]
    exact sum_le_sum fun j _ => (hall j).le
  rw [map_smul,smul_eq_mul] at hle
  exact ha.not_ge (hle.trans (mul_le_mul_of_nonneg_left (hm w hw) hap.le))

theorem small_inside (hh : h ∈ D.C) (v : Fin (n+1) → ρ → ℝ) {a : ℝ} (ha : 1 < a) :
    ∃ t : ℝ, 0 < t ∧ Good D h (t • v) ∧
      ∀ s, D.K (corner h (t • v) s) ⊆ D.K (a • h) := by
  have ht := (small hh v).and (small (D.scale hh (sub_pos.mpr ha)) (-v))
  obtain ⟨t,ht,hg,hg'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,hg,?_⟩
  intro s x hx i
  have he : corner ((a-1) • h) (t • -v) s = a • h - corner h (t • v) s := by
    simp only [corner,sub_smul,one_smul,smul_neg,Pi.neg_apply,sum_neg_distrib]
    abel
  have hs := hg' s
  rw [he] at hs
  exact (hx i).trans (le_of_lt (sub_pos.mp (D.pos hs i)))

theorem alt_volume_zero (A : Finset (Fin (n+1)) → Set (Fin (n+1) → ℝ))
    (ha : ∀ s, IsCompact (A s))
    (h : ∀ z, ∃ j, ∀ s, j ∉ s → (z ∈ A (insert j s) ↔ z ∈ A s)) :
    alt (fun s => volume.real (A s)) = 0 := by
  have hm (s) := (ha s).measurableSet
  let f := fun (s : Finset (Fin (n+1))) (z : Fin (n+1) → ℝ) =>
    (-1 : ℝ) ^ (n+1 - s.card) * (A s).indicator 1 z
  have hi (s) : Integrable (f s) := by
    have h' : Integrable ((A s).indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff (hm s)).mpr (integrableOn_const (ha s).measure_ne_top)
    exact h'.const_mul _
  have hz (z) : ∑ s ∈ (univ : Finset (Fin (n+1))).powerset, f s z = 0 := by
    obtain ⟨j,hj⟩ := h z
    apply alt_zero (fun s => (A s).indicator 1 z) j
    intro s hs
    by_cases hx : z ∈ A s
    · rw [Set.indicator_of_mem ((hj s hs).mpr hx),Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem (mt (hj s hs).mp hx),Set.indicator_of_notMem hx]
  have he := integral_finsetSum (univ : Finset (Fin (n+1))).powerset
    (f := f) (μ := volume) fun s _ => hi s
  simp only [hz,integral_zero] at he
  refine Eq.trans ?_ he.symm
  unfold alt
  apply sum_congr rfl
  intro s _
  dsimp only [f]
  rw [integral_const_mul,integral_indicator_one (hm s)]

variable [DecidableEq ρ]

def basisTuple (I : Fin (n+1) → ρ) (j : Fin (n+1)) : ρ → ℝ := Pi.single (I j) 1

theorem unchanged {I : Fin (n+1) → ρ} {t : ℝ} (ht : 0 < t)
    {z : Fin (n+1) → ℝ} {j : Fin (n+1)} (hj : D.L (I j) z ≤ h (I j))
    {s : Finset (Fin (n+1))} (hs : j ∉ s) :
    z ∈ D.K (corner h (t • basisTuple I) (insert j s)) ↔
    z ∈ D.K (corner h (t • basisTuple I) s) := by
  rw [corner_self _ _ hs]
  have hv (l) : 0 ≤ (t • basisTuple I) l := smul_nonneg ht.le (Pi.single_nonneg.mpr zero_le_one)
  constructor
  · intro hz i
    by_cases hi : i = I j
    · subst i
      exact hj.trans ((le_add_of_nonneg_right (sum_nonneg (fun l _ => hv l))) (I j))
    have h' := hz i
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,basisTuple,Pi.single_eq_of_ne hi,smul_zero,
      add_zero] at h'
    exact h'
  exact fun hz i => (hz i).trans (le_add_of_nonneg_right (hv j i))

theorem value_support (hc : D.C.Nonempty) (hh : h ∈ D.C) (I : Fin (n+1) → ρ)
    (hne : form hc (basisTuple I) ≠ 0) :
    ∃ x ∈ (D.K h).extremePoints ℝ, ∀ j, D.L (I j) x = h (I j) := by
  by_contra hno
  obtain ⟨a,ha,hz⟩ := slack_scaled hh I hno
  obtain ⟨t,ht,hg,hs⟩ := small_inside hh (basisTuple I) ha
  have hzero : delta D h (t • basisTuple I) = 0 := by
    refine alt_volume_zero _ (fun s => (D.body (hg s)).compact) ?_
    intro z
    by_cases hall : z ∈ D.K (a • h)
    · obtain ⟨j,hj⟩ := hz z hall
      exact ⟨j,fun _ hs' => unchanged ht hj hs'⟩
    exact ⟨0,fun _ _ => iff_of_false (fun h' => hall (hs _ h')) (fun h' => hall (hs _ h'))⟩
  have hmul := (form hc).map_smul_univ (fun _ => t) (basisTuple I)
  have hleft : form hc (t • basisTuple I) = 0 := (at_base hc hg).trans hzero
  change form hc (t • basisTuple I) = _ at hmul
  rw [hmul,smul_eq_mul] at hleft
  exact (mul_ne_zero (prod_ne_zero_iff.mpr (fun _ _ => ht.ne')) hne) hleft

end AlgebraicLifting.LogConcave.Polar
