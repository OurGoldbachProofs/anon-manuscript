import AlgebraicLifting.MinkowskiExist.Corner
import AlgebraicLifting.LogConcave.Slots

/-! Bounding a thin corner by a shrinking cube preserves every mixed coefficient below top degree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise

namespace Corner

theorem vanish (d : ℕ) (f : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → (∑ i ∈ range (d+1), f i * t^i) ∈ Set.Icc 0 (t^d))
    (k : ℕ) (hk : k < d) : f k = 0 := by
  induction d generalizing f k with
  | zero => omega
  | succ d ih =>
    have ht : Continuous (fun t : ℝ => ∑ i ∈ range (d+1+1), f i * t^i) := by fun_prop
    have hc : Continuous (fun t : ℝ => t^(d+1)) := by fun_prop
    have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), (∑ i ∈ range (d+1+1), f i * t^i) ∈ Set.Icc 0 (t^(d+1)) :=
      by filter_upwards [self_mem_nhdsWithin] with t ht'; exact h t ht'
    have he := le_of_tendsto_of_tendsto ht.continuousWithinAt hc.continuousWithinAt
      (h'.mono fun _ h'' => h''.2)
    have hl := ge_of_tendsto ht.continuousWithinAt (h'.mono fun _ h'' => h''.1)
    have hz : f 0 = 0 := by
      simp only [sum_range_succ',zero_pow (Nat.succ_ne_zero _),mul_zero,sum_const_zero,pow_zero,
        mul_one,zero_add] at he hl
      exact le_antisymm he hl
    cases k with
    | zero => exact hz
    | succ k =>
      apply ih (fun j => f (j+1)) _ k (by omega)
      intro t htp
      have e := h t htp
      rw [sum_range_succ',hz,zero_mul,add_zero,pow_succ] at e
      simp only [pow_succ,← mul_assoc,← sum_mul] at e
      exact ⟨nonneg_of_mul_nonneg_left e.1 htp,le_of_mul_le_mul_right e.2 htp⟩

variable (n : ℕ)
theorem layer {t : ℝ} (ht : 0 < t) :
    (cube n) + t • (cube n) ⊆ ((cube n) + t • (cut n)) ∪ ({1} + t • (cube n)) := by
  rintro _ ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
  change a + t • b ∈ _
  by_cases h : ∀ i, 1 ≤ a i + t * b i
  · right
    let c := (a + t • b) - 1
    refine Set.mem_add.mpr ⟨1,rfl,c,?_,by dsimp [c]; abel⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    constructor
    · intro i
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (h i))
    intro i
    apply (inv_mul_le_iff₀ ht).mpr
    change a i + t * b i - 1 ≤ t * 1
    linarith only [show a i ≤ 1 from ha.2 i,
      mul_le_mul_of_nonneg_left (show b i ≤ 1 from hb.2 i) ht.le]
  push Not at h
  obtain ⟨i,hi⟩ := h
  left
  let x := Function.update a i (a i + t * b i)
  let y := Function.update b i 0
  have hx : x ∈ (cube n) := by
    constructor <;> intro j <;> by_cases hj : j = i
    · rw [hj,show x i = _ from Function.update_self ..]
      exact add_nonneg (ha.1 i) (mul_nonneg ht.le (hb.1 i))
    · rw [show x j = _ from Function.update_of_ne hj ..]
      exact ha.1 j
    · rw [hj,show x i = _ from Function.update_self ..]
      exact hi.le
    rw [show x j = _ from Function.update_of_ne hj ..]
    exact ha.2 j
  have hy : y ∈ (cut n) := by
    apply wall_mem _ (i := i) (Function.update_self ..)
    exact ⟨fun j => by by_cases hj : j = i <;> simp [hj]; exact hb.1 j,
      fun j => by by_cases hj : j = i <;> simp [hj]; exact hb.2 j⟩
  refine Set.mem_add.mpr ⟨x,hx,_,Set.mem_smul_set.mpr ⟨y,hy,rfl⟩,?_⟩
  funext j
  by_cases hj : j = i <;> simp [x,y,hj]


theorem squeeze {t : ℝ} (ht : 0 < t) :
    volume.real (cube n + t • cube n) - volume.real (cube n + t • cut n) ∈
      Set.Icc 0 (t^(n+3)) := by
  have hc := (cube_poly n).body
  have hq := (cut_poly n).body
  have hf := (hc.add (hq.smul t)).compact.union
    (isCompact_singleton (x := (1 : Fin (n+3) → ℝ)) |>.add (hc.smul t).compact)
  have h := (measureReal_mono (μ := volume) (layer n ht) hf.measure_ne_top).trans
    (measureReal_union_le _ _)
  rw [translate_volume,volume_dilate _ ht.le,cube_volume n,Fintype.card_fin,mul_one] at h
  refine ⟨sub_nonneg.mpr ?_,sub_le_iff_le_add'.mpr h⟩
  exact measureReal_mono (Set.add_subset_add Set.Subset.rfl (Set.image_mono (cut_le n)))
    (hc.add (hc.smul t)).compact.measure_ne_top

theorem coefficients (k : ℕ) (hk : k < n+3) :
    mixedCoeff (cube n) (cut n) k = mixedCoeff (cube n) (cube n) k := by
  let f := fun i => (↑((n+3).choose i) : ℝ) *
    (term (cube n) (cube n) i - term (cube n) (cut n) i)
  have he : f k = 0 := by
    apply vanish (n+3) f _ k hk
    intro t ht
    have h := squeeze n ht
    rw [volume_expansion (cube_poly n).body (cube_poly n).body ht.le,
      volume_expansion (cube_poly n).body (cut_poly n).body ht.le,Fintype.card_fin,
      ← sum_sub_distrib] at h
    refine Eq.mpr (congrArg (fun x => x ∈ Set.Icc 0 (t^(n+3))) (sum_congr rfl fun i _ => ?_)) h
    unfold f
    ring
  have hd : 0 < (↑((n+3).choose k) : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd.ne')
  unfold term at hh
  exact (div_left_inj₀ (by positivity)).mp hh.symm

end Corner
open Corner

theorem af_cap_body_counterexample_all (n : ℕ) :
    FinitePoly (cut n) ∧ FinitePoly (cube n) ∧
    0 < volume.real (cut n) ∧ 0 < volume.real (cube n) ∧
    (¬ ∃ s : ℝ, 0 < s ∧ ∃ v, cut n = s • cube n + {v}) ∧
    slots (n := n+1) (fun _ => cube n) (cut n) (cube n) ^ 2 =
      slots (n := n+1) (fun _ => cube n) (cut n) (cut n) *
      slots (n := n+1) (fun _ => cube n) (cube n) (cube n) := by
  refine ⟨cut_poly n,cube_poly n,cut_positive n,by rw [cube_volume]; norm_num,not_copy n,?_⟩
  have hij : (0 : Fin (n+3)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  rw [slots_repeat,slots_repeat,slots_repeat,form_one,form_two hij,coefficients n 1 (by omega),
    coefficients n 2 (by omega),← form_one 0 (Fin.succ 0),← form_two hij,sq]

end AlgebraicLifting.MinkowskiExist
