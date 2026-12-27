module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

structure Net (V : Type*) where
  adj : V → Finset V
  symm : ∀ {i j}, i ∈ adj j → j ∈ adj i
  self : ∀ i, i ∉ adj i

variable (G : Net V) (p : V → ℝ)

def free (S : Finset V) : Prop := ∀ i ∈ S, ∀ j ∈ S, i ∉ G.adj j

open Classical in
def mon (S : Finset V) : ℝ := if free G S then ∏ i ∈ S, p i else 0

def poly (S : Finset V) : ℝ := ∑ T ∈ S.powerset, mon G (-p) T

omit [DecidableEq V] in
@[simp] theorem mon_empty : mon G p ∅ = 1 := by simp [mon, free]
omit [DecidableEq V] in
@[simp] theorem poly_empty : poly G p ∅ = 1 := by simp [poly]

theorem free_insert (i : V) (S : Finset V) :
    free G (insert i S) ↔ free G S ∧ Disjoint S (G.adj i) := by
  constructor
  · exact fun h => ⟨fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk),
      disjoint_left.2 fun j hj => h j (mem_insert_of_mem hj) i (mem_insert_self ..)⟩
  rintro ⟨h, hd⟩ j hj k hk
  rcases mem_insert.1 hj with hj' | hj' <;> rcases mem_insert.1 hk with hk' | hk' <;> subst_vars
  · exact G.self _
  · exact fun h' => disjoint_left.1 hd hk' (G.symm h')
  · exact disjoint_left.1 hd hj'
  · exact h j hj' k hk'

theorem mon_insert {i : V} {S : Finset V} (hi : i ∉ S) :
    mon G p (insert i S) = if Disjoint S (G.adj i) then p i * mon G p S else 0 := by
  classical
  by_cases h : free G S <;> by_cases d : Disjoint S (G.adj i) <;>
    simp [mon, free_insert, prod_insert hi, h, d]

theorem poly_insert {i : V} {S : Finset V} (hi : i ∉ S) :
    poly G p (insert i S) = poly G p S - p i * poly G p (S \ G.adj i) := by
  have h : (S \ G.adj i).powerset =
      S.powerset.filter (fun T => Disjoint T (G.adj i)) := by
    ext T
    simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff, disjoint_left]
    grind
  unfold poly
  rw [sum_powerset_insert hi, h, sum_filter, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [mon_insert G (-p) (show i ∉ T from fun h => hi (mem_powerset.1 hT h))]
  split <;> simp

/-- On finite outcomes, an event is recorded by membership in the set of occurrences. -/
structure Law (V Ω : Type*) where
  space : Finset Ω
  wt : Ω → ℝ
  occ : Ω → Finset V
  nonneg : ∀ ω ∈ space, 0 ≤ wt ω
  unit : ∑ ω ∈ space, wt ω = 1

variable {Ω : Type*} (L : Law V Ω)

def clearMass (S : Finset V) : ℝ :=
  ∑ ω ∈ L.space, if Disjoint (L.occ ω) S then L.wt ω else 0

def hit (i : V) := 1 - clearMass L {i}

@[simp] theorem clearMass_empty : clearMass L ∅ = 1 := by simp [clearMass, L.unit]

theorem clearMass_nonneg (S : Finset V) : 0 ≤ clearMass L S := by
  apply sum_nonneg
  intro ω h
  split
  · exact L.nonneg _ h
  · exact le_rfl

theorem clearMass_anti {S T : Finset V} (h : T ⊆ S) : clearMass L S ≤ clearMass L T := by
  apply sum_le_sum
  intro ω hω
  split
  · rename_i hd
    simp [hd.mono_right h]
  · split
    · exact L.nonneg _ hω
    · exact le_rfl

/-- Independence tested on every subfamily's joint nonoccurrence. These cylinder
    events generate the full finite algebra, by inclusion-exclusion. -/
def dependency : Prop :=
  ∀ i S, i ∉ S → Disjoint S (G.adj i) →
    clearMass L (insert i S) = (1 - hit L i) * clearMass L S

theorem cutLower (dep : dependency G L) (upper : ∀ i, hit L i ≤ p i)
    {i : V} {S : Finset V} (hi : i ∉ S) :
    clearMass L S - p i * clearMass L (S \ G.adj i) ≤ clearMass L (insert i S) := by
  let T := S \ G.adj i
  have hs : T ⊆ S := sdiff_subset
  have h : clearMass L S - clearMass L (insert i S) ≤
      clearMass L T - clearMass L (insert i T) := by
    simp only [clearMass, ← sum_sub_distrib, disjoint_insert_right]
    refine sum_le_sum fun ω hω => ?_
    have hz := L.nonneg _ hω
    have hd : Disjoint (L.occ ω) S → Disjoint (L.occ ω) T := fun e => e.mono_right hs
    split_ifs <;> grind
  rw [dep i T (fun h => hi (hs h)) (disjoint_left.2 fun j hj => (mem_sdiff.1 hj).2)] at h
  dsimp [T] at h
  nlinarith [mul_le_mul_of_nonneg_right (upper i) (clearMass_nonneg L (S \ G.adj i))]

theorem comparison (g : Finset V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (dep : dependency G L) (upper : ∀ i, hit L i ≤ p i)
    (one : g ∅ = 1) (pos : ∀ S, 0 < g S)
    (step : ∀ i S, i ∉ S → g (insert i S) ≤ g S - p i * g (S \ G.adj i))
    (S : Finset V) : g S ≤ clearMass L S := by
  have rat (U : Finset V) : ∀ T ⊆ U, clearMass L T / g T ≤ clearMass L U / g U := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro T hT
      rcases eq_or_ssubset_of_subset hT with h | h
      · rw [h]
      obtain ⟨i, hi, ht⟩ := ssubset_iff_of_subset hT |>.1 h
      let W := U.erase i
      have hW : W ⊂ U := erase_ssubset hi
      have hiW : i ∉ W := notMem_erase _ _
      have hT' : T ⊆ W := subset_erase.2 ⟨hT, ht⟩
      refine (ih W hW T hT').trans ?_
      let c := clearMass L W / g W
      have hc : 0 ≤ c := div_nonneg (clearMass_nonneg ..) (pos _).le
      have h' : clearMass L (W \ G.adj i) ≤ c * g (W \ G.adj i) :=
        (div_le_iff₀ (pos _)).1 (ih W hW _ sdiff_subset)
      refine (le_div_iff₀ (pos U)).2 ?_
      change c * g U ≤ clearMass L U
      rw [show U = insert i W from (insert_erase hi).symm]
      refine (mul_le_mul_of_nonneg_left (step _ _ hiW) hc).trans ?_
      refine le_trans ?_ (cutLower G p L dep upper hiW)
      rw [mul_sub, show c * g W = clearMass L W from div_mul_cancel₀ _ (pos _).ne',
        mul_left_comm c]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h' (hp i)) _
  have k := rat S ∅ (empty_subset _)
  rw [clearMass_empty, one, div_one, le_div_iff₀ (pos _), one_mul] at k
  exact k

theorem shearerLower (hp : ∀ i, 0 ≤ p i)
    (dep : dependency G L) (upper : ∀ i, hit L i ≤ p i)
    (pos : ∀ S, 0 < poly G p S) (S : Finset V) : poly G p S ≤ clearMass L S :=
  comparison G p L _ hp dep upper (poly_empty G p) pos
    (fun _ _ hi => (poly_insert G p hi).le) S

theorem localLemma (x : V → ℝ) (hne : ∀ i, 0 ≤ x i) (hlt : ∀ i, x i < 1)
    (dep : dependency G L)
    (upper : ∀ i, hit L i ≤ x i * ∏ j ∈ G.adj i, (1 - x j))
    (S : Finset V) : 0 < (∏ j ∈ S, (1 - x j)) ∧ (∏ j ∈ S, (1 - x j)) ≤ clearMass L S := by
  have pos (T : Finset V) : 0 < ∏ j ∈ T, (1 - x j) :=
    prod_pos fun j _ => sub_pos.2 (hlt j)
  refine ⟨pos S, comparison G _ L (fun U => ∏ j ∈ U, (1 - x j))
    (fun i => mul_nonneg (hne i) (pos _).le) dep upper (by simp) pos ?_ S⟩
  intro i T hi
  let f := fun j => 1 - x j
  have hz : (∏ j ∈ G.adj i \ (T ∩ G.adj i), f j) ≤ 1 :=
    prod_le_one₀ (fun j _ => (sub_pos.2 (hlt j)).le)
      (fun j _ => sub_le_self 1 (hne j))
  have hs : (∏ j ∈ G.adj i, f j) ≤ ∏ j ∈ T ∩ G.adj i, f j := by
    rw [← prod_sdiff (inter_subset_right (s₁ := T) (s₂ := G.adj i))]
    exact mul_le_of_le_one_left (pos _).le hz
  have H := mul_le_mul_of_nonneg_right hs (pos (T \ G.adj i)).le
  have he : (∏ j ∈ T ∩ G.adj i, f j) * (∏ j ∈ T \ G.adj i, f j) = ∏ j ∈ T, f j := by
    rw [mul_comm, ← prod_union (by simp [disjoint_left]; grind), sdiff_union_inter]
  change (∏ j ∈ insert i T, f j) ≤ (∏ j ∈ T, f j) -
    x i * (∏ j ∈ G.adj i, f j) * (∏ j ∈ T \ G.adj i, f j)
  rw [prod_insert hi, show f i = 1 - x i by rfl, sub_mul, one_mul, mul_assoc]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (hne i)
  exact H.trans he.le

theorem uniformBound {d : ℕ} (hd : 0 < d) :
    1 / (Real.exp 1 * (d + 1)) ≤
      (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have h : 0 < (d : ℝ) := by positivity
  have h' : ((1 : ℝ) / d + 1) ^ d ≤ Real.exp 1 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d) ?_
    rw [← Real.exp_nat_mul, mul_one_div_cancel h.ne']
  have h'' : (1 - 1 / ((d : ℝ) + 1)) = (1 / (d : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [h'', inv_pow, one_div, mul_inv, mul_comm (Real.exp 1)⁻¹]
  rw [one_div (↑d + 1 : ℝ)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h') (by positivity)

theorem symmetricLemma {d : ℕ} (hd : ∀ i, #(G.adj i) ≤ d)
    (dep : dependency G L) (bound : ∀ i, Real.exp 1 * hit L i * (d + 1) ≤ 1)
    (S : Finset V) : 0 < clearMass L S := by
  have upper (i : V) : hit L i ≤ 1 / (Real.exp 1 * (d + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [bound i]
  by_cases he : d = 0
  · subst d
    have v : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have u := localLemma G L (fun _ => 1 / Real.exp 1) (fun _ => by positivity)
      (fun _ => by rw [one_div]; exact inv_lt_one_of_one_lt₀ v) dep (by
        intro i
        have hi : G.adj i = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero (hd i))
        simpa [hi] using upper i) S
    exact u.1.trans_le u.2
  have h : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  let b := 1 / ((d : ℝ) + 1)
  have hb : b < 1 := by unfold b; rw [one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hn : 0 ≤ b := by unfold b; positivity
  have u := localLemma G L (fun _ => b) (fun _ => hn) (fun _ => hb) dep (by
    intro i
    rw [prod_const]
    refine (upper i).trans ((uniformBound (Nat.pos_of_ne_zero he)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_pos.2 hb).le (sub_le_self 1 hn) (hd i)) hn) S
  exact u.1.trans_le u.2

end ExpandersDiscrepancyAndTucker.Events
