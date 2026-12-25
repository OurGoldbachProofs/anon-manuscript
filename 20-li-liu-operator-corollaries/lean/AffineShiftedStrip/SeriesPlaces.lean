import AffineShiftedStrip.SeriesEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Places
open Polynomial Singular
open scoped Classical
variable {K : Type*} [Field K]

abbrev Place (K : Type*) [Field K] := {P : K[X] // P.Monic ∧ Irreducible P}

def deg (P : Place K) := P.1.natDegree
def divides (h : K[X]) (P : Place K) : Prop := P.1 ∣ h

theorem deg_pos (P : Place K) : 1 ≤ deg P := P.2.2.natDegree_pos

variable (s : Finset (Place K))
def divOn (h : K[X]) (P : s) : Prop := divides h P.1

theorem modulus_budget {h : K[X]} (hh : h ≠ 0) :
    (univ.filter (divOn s h)).card ≤ h.natDegree :=
  divisor_budget (P := fun i : s => i.1.1)
    (Subtype.val_injective.comp Subtype.val_injective).injOn
    (fun i _ => i.1.2.1) (fun i _ => i.1.2.2) hh (fun _ hi => (mem_filter.mp hi).2)

variable [Fintype K]

def norm (P : Place K) := sizes (Fintype.card K) deg P

theorem norm_ge (P : Place K) : 2 ≤ norm P :=
  sizes_ge Fintype.one_lt_card deg_pos P

theorem two_degree (P : Place K) (he : norm P = 2) :
    Fintype.card K = 2 ∧ deg P = 1 := by
  unfold norm sizes at he
  have h2 : (Fintype.card K)^deg P = 2 := by exact_mod_cast he
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hle := Nat.le_self_pow (Nat.ne_of_gt (deg_pos P)) (Fintype.card K)
  have he' : Fintype.card K = 2 := by omega
  have hle' : deg P ≤ 1 := (Nat.pow_le_pow_iff_right hq).mp (by rw [pow_one]; omega)
  exact ⟨he',le_antisymm hle' (deg_pos P)⟩

theorem convergence (K : Type*) [Field K] [Fintype K] :
    HasProd (fun i : Place K => neutral (norm i)) (constantInf (norm (K := K))) ∧
      0 < constantInf (norm (K := K)) :=
  baseline_converges Fintype.one_lt_card deg_pos
    (fun _ => prime_count (P := fun i : Place K => i.1) Subtype.val_injective.injOn
      (fun i _ => i.2.1) (fun i _ => i.2.2))

theorem finite_degrees (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Set.Finite {i : Place K | deg i ≤ n} := by
  let A := {i : Place K | deg i ≤ n}
  let f (i : A) : degreeLT K (n+1) :=
    ⟨i.1.1,mem_degreeLT.mpr ((degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le i.2))))⟩
  let : Finite (degreeLT K (n+1)) := Finite.of_injective _
    (degreeLTEquiv K (n+1)).injective
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : degreeLT K (n+1) => x.1) e)))

def table (K : Type*) [Field K] [Fintype K] (n : ℕ) := (finite_degrees K n).toFinset

theorem mem_table (P : Place K) (n : ℕ) : P ∈ table K n ↔ deg P ≤ n := by
  simp [table]

def degOn (P : s) := deg P.1
def normOn (P : s) := norm P.1
theorem degree_count :
    CountBound (Fintype.card K) (degOn s) univ :=
  prime_count (P := fun i : s => i.1.1)
    (Subtype.val_injective.comp Subtype.val_injective).injOn
    (fun i _ => i.1.2.1) (fun i _ => i.1.2.2)

theorem two_count : (twos (normOn s)).card ≤ 2 := by
  by_cases hq : Fintype.card K = 2
  · have hl := degree_count s 1
    rw [hq,pow_one,mul_one] at hl
    refine (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,?_⟩)).trans hl
    exact (two_degree i.1 (mem_filter.mp hi).2).2
  · have he : twos (normOn s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact hq (two_degree i.1 (mem_filter.mp hi).2).1
    simp [he]

def globalB (h : K[X]) := tail norm s * B (normOn s) (divOn s h)

theorem tail_bounds : 0 < tail norm s ∧ tail norm s ≤ 1 :=
  tail_interval norm norm_ge (convergence K).1 (convergence K).2 s

theorem globalB_pos (h : K[X]) : 0 < globalB s h :=
  mul_pos (tail_bounds s).1
    (B_pos Fintype.one_lt_card (fun i : s => deg_pos i.1) _)

set_option maxHeartbeats 900000 in
theorem globalB_log {h : K[X]} (hh : h ≠ 0) :
    globalB s h ≤ 16 * Real.exp 16 * Real.log ((h.natDegree:ℝ)+2) :=
  (mul_le_of_le_one_left (B_pos Fintype.one_lt_card
    (j := degOn s) (fun i => deg_pos i.1) (divOn s h)).le (tail_bounds s).2).trans
    (B_log Fintype.one_lt_card (j := degOn s) (fun i => deg_pos i.1) (degree_count s) (two_count s)
      (modulus_budget s hh))

def ordinaryInf (h : K[X]) := limitS norm (fun _ => False) (divides h)

theorem criterion {h : K[X]} (hh : h ≠ 0)
    (hs : ∀ P, deg P ≤ max 1 h.natDegree → P ∈ s) :
    ordinaryInf h = if missing (normOn s) (divOn s h) = 0 then globalB s h else 0 := by
  refine limit_admissible norm norm_ge (convergence K).1 s _ ?_
  intro P hn
  exact ⟨fun e => hn (hs P ((two_degree P e).2.trans_le (le_max_left _ _))),
    fun e => hn (hs P ((natDegree_le_of_dvd e hh).trans (le_max_right _ _)))⟩

theorem upper_bound {h : K[X]} (hh : h ≠ 0)
    (hs : ∀ P, deg P ≤ max 1 h.natDegree → P ∈ s) :
    ordinaryInf h ≤ normPhi (normOn s) (divOn s h) := by
  have he := criterion s hh hs
  have ht := upper (normOn s) (fun i => norm_ge i.1) (divOn s h)
  rw [admissibility (normOn s) (fun i : s => norm_ge i.1)] at ht
  rw [he]
  split
  next hm =>
    rw [ite_eq_left hm] at ht
    exact (mul_le_of_le_one_left (B_pos Fintype.one_lt_card (j := degOn s)
      (fun i => deg_pos i.1) (divOn s h)).le (tail_bounds s).2).trans ht
  next hm => rwa [ite_eq_right hm] at ht

/-- Global local-factor lower bound for a coprime nonconstant slope.
    `cover` means the selected displacement contains every missing linear place. -/
theorem slope_bound {h c w : K[X]} (hh : h ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0)
    (hs : ∀ P, deg P ≤ max 1 (max c.natDegree (h*w).natDegree) → P ∈ s)
    (cop : IsCoprime c (h*w))
    (cover : ∀ P : Place K, norm P = 2 → ¬P.1 ∣ c → P.1 ∣ h*w) :
    constantInf (norm (K := K)) * normPhi (normOn s) (divOn s h) *
      normPhi (normOn s) (divOn s c) ≤ limitS norm (divides c) (divides (h*w)) := by
  have hs' (P : Place K) (hn : P ∉ s) : norm P ≠ 2 ∧ ¬divides c P ∧ ¬divides (h*w) P :=
    ⟨fun e => hn (hs P ((two_degree P e).2.trans_le (le_max_left _ _))),
     fun e => hn (hs P ((natDegree_le_of_dvd e hc).trans
      ((le_max_left _ _).trans (le_max_right _ _)))),
     fun e => hn (hs P ((natDegree_le_of_dvd e (mul_ne_zero hh hw)).trans
      ((le_max_right _ _).trans (le_max_right _ _))))⟩
  have he := infinite_table norm norm_ge (convergence K).1 s _ _ hs'
  have hl := slope_lower (normOn s) (fun i => norm_ge i.1)
    (divOn s h) (divOn s c) (divOn s (h*w)) (fun _ e => dvd_mul_of_dvd_left e _)
    (fun i e e' => i.1.2.2.not_isUnit (cop.isRelPrime e e')) (fun i => cover i.1)
  rw [limitS,he.tprod_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (tail_bounds s).1.le)
  have hp := constant_pos (normOn s) (fun i => norm_ge i.1)
  change _ ≤ (constantInf (norm (K := K)) / primeConstant (normOn s)) * _
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hp.ne']

end Places
end AffineShiftedStrip
