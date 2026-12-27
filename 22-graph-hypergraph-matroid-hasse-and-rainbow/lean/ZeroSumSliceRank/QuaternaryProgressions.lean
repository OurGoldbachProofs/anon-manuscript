module
public import ZeroSumSliceRank.ParityFibers
public import ZeroSumSliceRank.TensorPowers

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {N : Type*} [DecidableEq N] [Fintype N]

def parity (x : N → ZMod 4) (i : N) : ZMod 2 := (x i).val
def upper (x : ZMod 4) : ZMod 2 := ↑(x.val / 2)

theorem parity_test : ∀ x y z : ZMod 4, (x.val : ZMod 2) = y.val →
    upper x + ((upper y + (y.val : ZMod 2)) + (1 + z.val)) =
      if x+y = z+z then 1 else 0 := by decide

theorem class_test : ∀ x y : ZMod 4, (x+x = y+y ↔ (x.val : ZMod 2) = y.val) := by decide

def cluster (A : Finset (N → ZMod 4)) (u : N → ZMod 2) := A.filter fun x => parity x = u

omit [DecidableEq N] in
theorem test_product (A : Finset (N → ZMod 4)) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x+y = z+z → x = y) (u : N → ZMod 2) (x y : ↥(cluster A u))
    (v : N → ZMod 2) (hv : v ∈ A.image parity) :
    (∏ i, (upper (x.val i) + ((upper (y.val i) + parity y.val i) + (1+v i)))) =
      if x = y then (if u = v then 1 else 0) else 0 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,hpx⟩ := mem_filter.mp x.property
  obtain ⟨hy,hpy⟩ := mem_filter.mp y.property
  have eq : (x.val + y.val = z+z) ↔ x = y ∧ u = parity z := by
    constructor
    · intro e
      have he := h _ hx _ hy z hz e
      refine ⟨Subtype.ext he, hpx.symm.trans ?_⟩
      rw [← he] at e
      exact funext fun i => (class_test _ _).mp (congrFun e i)
    rintro ⟨rfl,hu⟩
    exact funext fun i => (class_test _ _).mpr (congrFun (hpx.trans hu) i)
  have step (i : N) := parity_test (x.val i) (y.val i) (z i) (congrFun (hpx.trans hpy.symm) i)
  simp only [parity, step, Fintype.prod_ite_zero, prod_const_one]
  simp only [show (∀ i, x.val i + y.val i = z i + z i) ↔ x = y ∧ u = parity z from
    (funext_iff (f := x.val+y.val) (g := z+z)).symm.trans eq]
  split_ifs <;> grind

theorem heavy_count (A : Finset (N → ZMod 4)) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x+y = z+z → x = y) (k : ℕ) :
    ((A.image parity).filter fun u => 2*(light (univ : Finset N) k).card <
      (cluster A u).card).card ≤ (tailSets (univ : Finset N) k).card := by
  let D : Finset N := univ
  let Z := (A.image parity).filter fun u => 2*(light D k).card < (cluster A u).card
  obtain ⟨s, hs, w, hn, hw, hk⟩ := pivot_weights (field_chain (ZMod 2)) Z (tailSets D k)
    (fun T z => ∏ i ∈ T, (1+z i))
  suffices s = ∅ by simpa [this, Z, D] using hn
  by_contra hne
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hne
  exact fiber_limit D Z (fun x : ↥(cluster A u) => fun i => upper (x.val i))
    (fun y => fun i => upper (y.val i) + parity y.val i) (fun z i => 1+z i) u (hs hu) k
    (by rw [Fintype.card_coe]; exact (mem_filter.mp (hs hu)).2) w (hw u hu) hk
    (fun x y v hv => test_product A h u x y v (mem_filter.mp hv).1)

omit [Fintype N] in
theorem layer_payment (D : Finset N) (m : ℕ) (hm : m ≤ 2*D.powerset.card) :
    m ≤ 2*(D.powerset.filter fun T => 2*(light D T.card).card < m).card := by
  let F := D.powerset.filter fun T => 2*(light D T.card).card < m
  by_cases h : D.powerset ⊆ F
  · exact hm.trans (Nat.mul_le_mul_left _ (card_le_card h))
  obtain ⟨T,hT,he⟩ := not_subset.mp h
  have hn : (D.powerset.filter fun t => t ∉ F).Nonempty := ⟨T, mem_filter.mpr ⟨hT,he⟩⟩
  obtain ⟨U,hu,hl⟩ := exists_min_image _ Finset.card hn
  have hsub : light D U.card ⊆ F := by
    intro t ht
    by_contra he'
    exact (mem_filter.mp ht).2.not_ge (hl t (mem_filter.mpr ⟨(mem_filter.mp ht).1,he'⟩))
  have hbound : m ≤ 2*(light D U.card).card :=
    le_of_not_gt fun ee => (mem_filter.mp hu).2 (mem_filter.mpr ⟨(mem_filter.mp hu).1,ee⟩)
  exact hbound.trans (Nat.mul_le_mul_left _ (card_le_card hsub))

theorem clp_count (A : Finset (N → ZMod 4)) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x+y = z+z → x = y) :
    A.card ≤ 2 * ∑ T ∈ (univ : Finset N).powerset, (tailSets univ T.card (N := N)).card := by
  let D : Finset N := univ
  let Z := A.image parity
  have eq : A.card = ∑ u ∈ Z, (cluster A u).card :=
    card_eq_sum_card_fiberwise (f := parity) fun _ hx => mem_image_of_mem _ hx
  rw [eq]
  have hm (u) : (cluster A u).card ≤ 2*D.powerset.card := by
    have hin : Set.InjOn (fun x : N → ZMod 4 => fun i => upper (x i)) (cluster A u) := by
      intro x hx y hy e
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have aux : ∀ a b : ZMod 4, (a.val : ZMod 2) = b.val → upper a = upper b → a = b := by decide
      exact funext fun i => aux _ _ (congrFun he i) (congrFun e i)
    have hn := (card_image_of_injOn hin).symm.le.trans (card_le_univ _)
    simp only [Fintype.card_fun, ZMod.card] at hn
    rw [card_powerset, card_univ]
    omega
  refine le_trans (sum_le_sum fun u (_ : u ∈ Z) => layer_payment D _ (hm u)) ?_
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro T _
  simpa only [Z, D, tailSets, card_filter] using heavy_count A h T.card


omit [Fintype N] [DecidableEq N] in
theorem clp_series (D : Finset N) {t : ℚ} (ht : 0 < t) (ht' : t ≤ 1) :
    (↑(∑ T ∈ D.powerset, (tailSets D T.card).card) : ℚ) * t^D.card ≤
      ((t^2+1)*(t+1))^D.card := by
  have step (x : ℚ) : (x+1)^D.card = ∑ T ∈ D.powerset, x^T.card := by
    simpa using (sum_pow_mul_eq_add_pow x 1 D).symm
  rw [mul_pow, step, step, sum_mul_sum, Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro T _
  calc
    _ = ∑ _ ∈ tailSets D T.card, t^D.card := by simp
    _ ≤ ∑ U ∈ tailSets D T.card, (t^2)^T.card*t^U.card := by
      apply sum_le_sum
      intro U hu
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one ht.le ht' (mem_filter.mp hu).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity

theorem clp_raw (A : Finset (N → ZMod 4)) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x+y = z+z → x = y) :
    (A.card : ℚ) ≤ 2*(36108/10000)^Fintype.card N := by
  let t : ℚ := 657/1000
  have hbase : (t^2+1)*(t+1) ≤ (36108/10000)*t := by norm_num [t]
  have he := clp_series (univ : Finset N) (t := t) (by norm_num [t]) (by norm_num [t])
  rw [card_univ] at he
  have hx := he.trans (pow_le_pow_left₀ (by unfold t; positivity) hbase _)
  rw [mul_pow] at hx
  have hb := le_of_mul_le_mul_right hx (by unfold t; positivity)
  have hc := clp_count A h
  exact le_trans (by exact_mod_cast hc :
    (A.card : ℚ) ≤ 2 * ↑(∑ T ∈ (univ : Finset N).powerset, (tailSets univ T.card (N := N)).card))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem clp (A : Finset (N → ZMod 4)) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x+y = z+z → x = y) :
    (A.card : ℚ) ≤ (36108/10000)^Fintype.card N := by
  apply remove_factor (c := 2) (by positivity)
  intro m
  let f := fun (a : Fin m → N → ZMod 4) (j : Fin m × N) => a j.1 j.2
  let T := Fintype.piFinset fun _ : Fin m => A
  have inj : Function.Injective f := fun _ _ e => funext fun i => funext fun j => congrFun e (i,j)
  have hp : ∀ x ∈ T.image f, ∀ y ∈ T.image f, ∀ z ∈ T.image f, x+y = z+z → x = y := by
    intro x hx y hy z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    apply congrArg f
    funext i
    exact h _ (Fintype.mem_piFinset.mp ha i) _ (Fintype.mem_piFinset.mp hb i) _
      (Fintype.mem_piFinset.mp hc i) (funext fun j => congrFun he (i,j))
  have hh := clp_raw _ hp
  rw [card_image_of_injective _ inj, Fintype.card_prod, Fintype.card_fin, mul_comm m, pow_mul] at hh
  simpa [T, Fintype.card_piFinset] using hh

end ZeroSumSliceRank
