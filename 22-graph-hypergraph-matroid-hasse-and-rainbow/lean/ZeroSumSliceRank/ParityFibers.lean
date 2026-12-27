module
public import ZeroSumSliceRank.PivotWeights

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

open Module
variable {K A N J C : Type*} [Field K]

theorem paired_kernel [Fintype A] [Fintype J]
    (X Y : J → A → K) (h : 2 * Fintype.card J < Fintype.card A) :
    ∃ a b : A → K, (∀ j, ∑ i, X j i * a i = 0) ∧
      (∀ j, ∑ i, Y j i * b i = 0) ∧ ∑ i, a i * b i ≠ 0 := by
  classical
  let f := Matrix.toLin' (Matrix.of X)
  let g := Matrix.toLin' (Matrix.of Y)
  let d := dotProductEquiv K A
  by_contra! he
  have sub : f.ker.map d.toLinearMap ≤ g.ker.dualAnnihilator := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro b hb
    exact he a b (fun j => congrFun (LinearMap.mem_ker.mp ha) j)
      (fun j => congrFun (LinearMap.mem_ker.mp hb) j)
  have he' := Submodule.finrank_mono sub
  rw [d.finrank_map_eq] at he'
  have hx := f.finrank_range_add_finrank_ker
  have hy := g.finrank_range_add_finrank_ker
  have hu := f.range.finrank_le
  have hv := g.range.finrank_le
  have hw := Subspace.finrank_add_finrank_dualAnnihilator_eq g.ker
  simp only [finrank_pi] at hx hy hu hv hw
  omega

variable [DecidableEq N]

def moment [Fintype A] (Z : Finset C) (a b : A → K) (w : C → K) :
    (A → A → C → K) →ₗ[K] K where
  toFun f := ∑ x, ∑ y, ∑ z ∈ Z, f x y z * w z * b y * a x
  map_add' := by intros; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; simp [mul_assoc, mul_sum]

theorem annihilate [Fintype A] (D : Finset N) (Z : Finset C)
    (X Y : A → N → K) (W : C → N → K)
    (a b : A → K) (w : C → K) (k : ℕ)
    (ha : ∀ T ⊆ D, T.card < k → (∑ x, (∏ i ∈ T, X x i) * a x) = 0)
    (hb : ∀ T ⊆ D, T.card < k → (∑ y, (∏ i ∈ T, Y y i) * b y) = 0)
    (hw : ∀ T ⊆ D, 2*k+T.card ≤ D.card → (∑ z ∈ Z, w z * ∏ i ∈ T, W z i) = 0) :
    moment Z a b w (fun x y z => ∏ i ∈ D, (X x i + (Y y i + W z i))) = 0 := by
  let u := fun i (x _ : A) (_ : C) => X x i
  let v := fun i (_ y : A) (_ : C) => Y y i
  let l := fun i (_ _ : A) (z : C) => W z i
  have eq : (fun x y z => ∏ i ∈ D, (X x i + (Y y i + W z i))) =
      ∏ i ∈ D, (u i + (v i + l i)) := by
    ext; simp [u,v,l]
  rw [eq, prod_add, map_sum]
  apply sum_eq_zero
  intro T ht
  rw [prod_add, mul_sum, map_sum]
  apply sum_eq_zero
  intro U hu
  let V := SDiff.sdiff (SDiff.sdiff D T) U
  have hT := mem_powerset.mp ht
  have hU := mem_powerset.mp hu
  have hV : V ⊆ D := sdiff_subset.trans sdiff_subset
  have factored : moment Z a b w
      ((∏ i ∈ T, u i) * ((∏ i ∈ U, v i) * ∏ i ∈ V, l i)) =
      (∑ x, (∏ i ∈ T, X x i) * a x) * (∑ y, (∏ i ∈ U, Y y i) * b y) *
        ∑ z ∈ Z, w z * ∏ i ∈ V, W z i := by
    simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
      Finset.prod_apply, u, v, l, sum_mul_sum]
    apply sum_congr rfl; intro x _
    simp only [sum_mul]
    rw [sum_comm (s := Z)]
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro z _
    ring
  refine factored.trans ?_
  by_cases hx : T.card < k
  · rw [ha T hT hx, zero_mul, zero_mul]
  by_cases hy : U.card < k
  · rw [hb U (hU.trans sdiff_subset) hy, mul_zero, zero_mul]
  have cnt : 2*k + V.card ≤ D.card := by
    have := card_sdiff_add_card_eq_card hT
    have := card_sdiff_add_card_eq_card hU
    unfold V
    omega
  rw [hw V hV cnt, mul_zero]

def light (D : Finset N) (k : ℕ) := D.powerset.filter (fun T => T.card < k)

def tailSets (D : Finset N) (k : ℕ) := D.powerset.filter (fun T => 2*k + T.card ≤ D.card)

theorem fiber_limit [Fintype A] [DecidableEq C] (D : Finset N) (Z : Finset C)
    (X Y : A → N → K) (W : C → N → K) (c : C) (hc : c ∈ Z)
    (k : ℕ) (hbig : 2 * (light D k).card < Fintype.card A)
    (w : C → K) (hw : w c = 1)
    (hkill : ∀ T ∈ tailSets D k, (∑ z ∈ Z, w z * ∏ i ∈ T, W z i) = 0)
    [DecidableEq A]
    (he : ∀ x y, ∀ z ∈ Z, (∏ i ∈ D, (X x i + (Y y i + W z i))) =
      if x = y then (if c = z then 1 else 0) else 0) : False := by
  obtain ⟨a,b,ha,hb,hne⟩ := paired_kernel
    (fun T : ↥(light D k) => fun x => ∏ i ∈ T.val, X x i)
    (fun T : ↥(light D k) => fun y => ∏ i ∈ T.val, Y y i) (by simpa)
  have hz := annihilate D Z X Y W a b w k
    (fun T hT ht => ha ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hT,ht⟩⟩)
    (fun T hT ht => hb ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hT,ht⟩⟩)
    (fun T hT ht => hkill T (mem_filter.mpr ⟨mem_powerset.mpr hT,ht⟩))
  apply hne
  refine Eq.trans ?_ hz
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [sum_eq_single_of_mem c hc]
    · rw [he _ _ _ hc]; simp [hw, mul_comm]
    intro z hz' hne'
    rw [he _ _ _ hz']
    simp [Ne.symm hne']
  intro y _ hne'
  apply sum_eq_zero
  intro z hz'
  rw [he _ _ _ hz']
  simp [Ne.symm hne']

end ZeroSumSliceRank
