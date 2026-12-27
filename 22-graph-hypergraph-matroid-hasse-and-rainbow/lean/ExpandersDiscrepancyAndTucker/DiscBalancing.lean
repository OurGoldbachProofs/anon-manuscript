module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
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
namespace ExpandersDiscrepancyAndTucker.Disc

variable {V I : Type*} [DecidableEq V] [Fintype I] [Fintype V]

omit [Fintype V] in
/-- Restrict the equations to free coordinates before applying rank-nullity. -/
theorem free_direction (F : I → Finset V) (U : Finset V) (B : Finset I)
    (hc : B.card < U.card) :
    ∃ d : V → ℝ, (∃ v ∈ U, d v ≠ 0) ∧ (∀ v ∉ U, d v = 0) ∧
      ∀ i ∈ B, ∑ v ∈ F i, d v = 0 := by
  let coord (v : V) : (U → ℝ) →ₗ[ℝ] ℝ :=
    if h : v ∈ U then LinearMap.proj (⟨v,h⟩ : U) else 0
  let A : (U → ℝ) →ₗ[ℝ] (B → ℝ) :=
    LinearMap.pi fun i : B => ∑ v ∈ F i, coord v
  have hn : A.ker ≠ ⊥ := by
    intro h
    have b := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp only [Module.finrank_pi, Fintype.card_coe] at b
    exact hc.not_ge b
  obtain ⟨x, hx, hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨fun v => coord v x, ?_, ?_, ?_⟩
  · by_contra! hf
    exact hn' (funext fun v => by simpa [coord, v.property] using hf v v.property)
  · intro v hv
    simp [coord, hv]
  · intro i hi
    have h := congrFun (LinearMap.mem_ker.mp hx) (⟨i, hi⟩ : B)
    simpa [A, LinearMap.sum_apply] using h

def reach (x d : ℝ) : ℝ := if 0 < d then (1 - x) / d else (-1 - x) / d

lemma reach_pos {x d : ℝ} (h : |x| < 1) (hd : d ≠ 0) : 0 < reach x d := by
  rcases abs_lt.mp h with ⟨h₁,h₂⟩
  unfold reach
  split
  · exact div_pos (by linarith) (by assumption)
  · exact div_pos_of_neg_of_neg (by linarith) (by grind)

lemma reach_eq {x d : ℝ} (hd : d ≠ 0) : |x + reach x d * d| = 1 := by
  unfold reach
  split <;> rw [div_mul_cancel₀ _ hd] <;> simp

lemma reach_bound {x d a : ℝ} (h : |x| ≤ 1) (hd : d ≠ 0) (ha : 0 < a)
    (hmin : a ≤ reach x d) : |x + a * d| ≤ 1 := by
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  unfold reach at hmin
  rw [abs_le]
  split at hmin
  next hpos =>
    have := (le_div_iff₀ hpos).mp hmin
    constructor <;> nlinarith
  next hneg =>
    have := (le_div_iff_of_neg (show d < 0 by grind)).mp hmin
    constructor <;> nlinarith

def free (x : V → ℝ) := univ.filter fun v => |x v| < 1

theorem move_to_wall (F : I → Finset V) (B : Finset I)
    (x : V → ℝ) (hx : ∀ v, |x v| ≤ 1) (hc : B.card < (free x).card) :
    ∃ y : V → ℝ, (∀ v, |y v| ≤ 1) ∧ (∀ v ∉ free x, y v = x v) ∧
      free y ⊂ free x ∧ ∀ i ∈ B, ∑ v ∈ F i, y v = ∑ v ∈ F i, x v := by
  obtain ⟨d, ⟨v, hv, hd⟩, hz, he⟩ := free_direction F (free x) B hc
  let D := (free x).filter (fun u => d u ≠ 0)
  obtain ⟨w, hw, hmin⟩ := exists_min_image D (fun u => reach (x u) (d u))
    ⟨v, mem_filter.mpr ⟨hv, hd⟩⟩
  obtain ⟨hwf,hwd⟩ := mem_filter.mp hw
  let a := reach (x w) (d w)
  have ha : 0 < a := reach_pos (mem_filter.mp hwf).2 hwd
  let y (u : V) := x u + a * d u
  have fixed (u : V) (hu : u ∉ free x) : y u = x u := by simp [y, hz u hu]
  refine ⟨y, ?_, fixed, ?_, ?_⟩
  · intro u
    by_cases hu : d u = 0
    · simpa [y, hu] using hx u
    · exact reach_bound (hx u) hu ha (hmin u (mem_filter.mpr
        ⟨by by_contra b; exact hu (hz u b), hu⟩))
  · have sub : free y ⊆ free x := by
      intro u hu
      by_contra h
      exact h (by simpa only [free, mem_filter, fixed u h] using hu)
    refine (ssubset_iff_of_subset sub).mpr ⟨w, hwf, ?_⟩
    simp [free, y, a, reach_eq hwd]
  · intro i hi
    simp [y, sum_add_distrib, ← mul_sum, he i hi]

omit [Fintype V] in
/-- If some equation still contains more than t free coordinates,
then fewer equations contain at least t than there are free coordinates. -/
theorem active_count {t : ℕ} (F : I → Finset V) (U : Finset V)
    (degree : ∀ v, (univ.filter fun i => v ∈ F i).card ≤ t)
    (large : ∃ i, t < (U.filter fun v => v ∈ F i).card) :
    (univ.filter fun i => t ≤ (U.filter fun v => v ∈ F i).card).card < U.card := by
  let w (i : I) := (U.filter fun v => v ∈ F i).card
  let B := univ.filter fun i => t ≤ w i
  obtain ⟨j,hj⟩ := large
  apply Nat.lt_of_mul_lt_mul_right (a := t)
  calc
    B.card * t = ∑ _i ∈ B, t := by simp
    _ < ∑ i ∈ B, w i := sum_lt_sum (fun _ h => (mem_filter.mp h).2)
      ⟨j, mem_filter.mpr ⟨mem_univ _,hj.le⟩,hj⟩
    _ ≤ ∑ i, w i := sum_le_sum_of_subset (subset_univ B)
    _ = ∑ v ∈ U, (univ.filter fun i => v ∈ F i).card := by
      simp only [w, card_filter]; rw [sum_comm]
    _ ≤ ∑ _v ∈ U, t := sum_le_sum fun v _ => degree v
    _ = U.card * t := by simp

theorem rounding_error {x y : V → ℝ} (fixed : ∀ v ∉ free x, y v = x v)
    {c : ℝ} (loss : ∀ v, |y v - x v| ≤ c) {s : Finset V} (zero : ∑ v ∈ s, x v = 0) :
    |∑ v ∈ s, y v| ≤ ((free x).filter fun v => v ∈ s).card * c := by
  have he : ∑ v ∈ s, y v = ∑ v ∈ (free x).filter (fun v => v ∈ s), (y v - x v) := by
    rw [show (free x).filter (fun v => v ∈ s) = s.filter (fun v => v ∈ free x) by
        ext; simp [and_comm], sum_filter]
    calc
      _ = ∑ v ∈ s, (y v - x v) := by rw [sum_sub_distrib, zero, sub_zero]
      _ = _ := sum_congr rfl fun v _ => by
        split
        · rfl
        · next h => rw [fixed v h, sub_self]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul ((free x).filter fun v => v ∈ s) (fun v => |y v - x v|) c
        (fun v _ => loss v))

def nearest (a : ℝ) := if a < 0 then (-1 : ℝ) else 1

lemma nearest_loss {a : ℝ} (h : |a| ≤ 1) : |nearest a - a| ≤ 1 := by
  rw [abs_le] at h ⊢
  unfold nearest
  split <;> constructor <;> linarith

lemma nearest_sign (a : ℝ) : |nearest a| = 1 := by
  unfold nearest
  split <;> norm_num

lemma nearest_fixed {a : ℝ} (h : |a| = 1) : nearest a = a := by
  rcases (abs_eq zero_le_one).mp h with h | h <;> norm_num [nearest, h]

theorem balance_aux {t : ℕ} (F : I → Finset V)
    (degree : ∀ v, (univ.filter fun i => v ∈ F i).card ≤ t) (U : Finset V)
    (x : V → ℝ) (hx : ∀ v, |x v| ≤ 1) (hU : U = free x) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ (∀ v ∉ U, z v = x v) ∧
      ∀ i, ∑ v ∈ F i, x v = 0 →
        |∑ v ∈ F i, z v| ≤ (max t (2 * t - 2) : ℕ) := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    subst U
    by_cases large : ∃ i, t < ((free x).filter fun v => v ∈ F i).card
    · obtain ⟨y, hy, fixed, sub, keep⟩ := move_to_wall F _ x hx
        (active_count F (free x) degree large)
      obtain ⟨z, hz, fixz, bound⟩ := ih _ sub y hy rfl
      have fixed' (v : V) (hv : v ∉ free x) : z v = x v :=
        (fixz v (fun h => hv (sub.1 h))).trans (fixed v hv)
      refine ⟨z, hz, fixed', ?_⟩
      intro i hi
      by_cases b : t ≤ ((free x).filter fun v => v ∈ F i).card
      · exact bound i ((keep i (mem_filter.mpr ⟨mem_univ i,b⟩)).trans hi)
      · have loss (v : V) : |z v - x v| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hx v,hz v])
        refine (rounding_error fixed' loss hi).trans ?_
        exact_mod_cast (show ((free x).filter fun v => v ∈ F i).card * 2 ≤
          max t (2 * t - 2) by omega)
    · push Not at large
      have fixed (v : V) (hv : v ∉ free x) : nearest (x v) = x v := by
        simp only [free,mem_filter,mem_univ,true_and,not_lt] at hv
        exact nearest_fixed ((hx v).antisymm hv)
      refine ⟨fun v => nearest (x v), fun _ => nearest_sign _, fixed, ?_⟩
      intro i hi
      refine (rounding_error fixed (fun v => nearest_loss (hx v)) hi).trans ?_
      rw [mul_one]
      exact_mod_cast (large i).trans (le_max_left t (2 * t - 2))

/-- The strengthened bound covers degree zero and is sharp for degrees one and two. -/
theorem beck_fiala_strong {t : ℕ} (F : I → Finset V)
    (degree : ∀ v, (univ.filter fun i => v ∈ F i).card ≤ t) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ ∀ i,
      |∑ v ∈ F i, z v| ≤ (max t (2 * t - 2) : ℕ) := by
  obtain ⟨z,hz,_,bound⟩ := balance_aux F degree _ (fun _ => 0)
    (by simp) rfl
  exact ⟨z,hz,fun i => bound i (by simp)⟩

theorem beck_fiala {t : ℕ} (ht : 1 ≤ t) (F : I → Finset V)
    (degree : ∀ v, (univ.filter fun i => v ∈ F i).card ≤ t) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ ∀ i, |∑ v ∈ F i, z v| ≤ 2 * (t : ℝ) - 1 := by
  obtain ⟨z,hz,h⟩ := beck_fiala_strong F degree
  refine ⟨z,hz,fun i => (h i).trans ?_⟩
  have b : max t (2 * t - 2) + 1 ≤ 2 * t := by omega
  rw [le_sub_iff_add_le]
  exact_mod_cast b

theorem degree_one_wall (x : Unit → ℝ) (hx : ∀ v, |x v| = 1) :
    |∑ v ∈ ({()} : Finset Unit), x v| = 1 := by simp [hx]

def triangleEdges (i : Fin 3) : Finset (Fin 3) := univ.erase i

theorem triangle_degree (v : Fin 3) : (univ.filter fun i => v ∈ triangleEdges i).card = 2 := by
  rw [show univ.filter (fun i => v ∈ triangleEdges i) = univ.erase v by
    ext; simp [triangleEdges,ne_comm]]
  simp

theorem triangle_wall (x : Fin 3 → ℝ) (hx : ∀ v, |x v| = 1) :
    ∃ i, |∑ v ∈ triangleEdges i, x v| = 2 := by
  have h (i : Fin 3) := (abs_eq zero_le_one).mp (hx i)
  have e (i : Fin 3) : ∑ v ∈ triangleEdges i, x v = (∑ v, x v) - x i :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
  simp_rw [e, Fin.sum_univ_succ]
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c
  · exact ⟨0, by norm_num [a,b,c]⟩
  · exact ⟨2, by norm_num [a,b,c]⟩
  · exact ⟨1, by norm_num [a,b,c]⟩
  · exact ⟨0, by norm_num [a,b,c]⟩
  · exact ⟨0, by norm_num [a,b,c]⟩
  · exact ⟨1, by norm_num [a,b,c]⟩
  · exact ⟨2, by norm_num [a,b,c]⟩
  · exact ⟨0, by norm_num [a,b,c]⟩

end ExpandersDiscrepancyAndTucker.Disc
