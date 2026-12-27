import Mathlib
import EffectivePCFAndArborealGalois.BinaryPortraits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.FixedLeaves

export EffectivePCFAndArborealGalois.BinaryPortraits (W Leaf move wreath order splitEquiv card_fork Fork)

def Miss (n : ℕ) (w : W n) : Prop := ∀ v : Leaf n, move n w v ≠ v

abbrev D (n : ℕ) := { w : W n // Miss n w }

theorem misses (n : ℕ) (w : W (n+1)) :
    Miss (n+1) w ↔ (wreath n w).flip ≠ 1 ∨
      Miss n ((wreath n w).part 1) ∧ Miss n ((wreath n w).part (-1)) := by
  let a := wreath n w
  have h (i : ℤˣ) (v : Leaf n) :
      move (n+1) w (i,v) = (i,v) ↔ a.flip = 1 ∧ move n (a.part i) v = v := by
    change (a.flip*i, move n (a.part i) v) = (i,v) ↔ _
    rw [Prod.mk.injEq, mul_eq_right]
  constructor
  · intro hu
    by_cases ht : a.flip = 1
    · exact Or.inr ⟨fun v hv => hu (1,v) ((h _ _).mpr ⟨ht,hv⟩),
        fun v hv => hu (-1,v) ((h _ _).mpr ⟨ht,hv⟩)⟩
    · exact Or.inl ht
  · intro hu v
    change ℤˣ × Leaf n at v
    rcases v with ⟨i,v⟩
    intro he
    obtain ⟨hf,hv⟩ := (h i v).mp he
    obtain ⟨hl,hr⟩ := hu.resolve_left (not_not.mpr hf)
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact hl v hv
    · exact hr v hv

def join (n : ℕ) (i : ℤˣ) (l r : W n) : W (n+1) :=
  (wreath n).symm ((splitEquiv _).symm (i,l,r))

theorem joined (n : ℕ) (u : W (n+1)) :
    join n (wreath n u).flip ((wreath n u).part 1) ((wreath n u).part (-1)) = u := by
  exact (congrArg (wreath n).symm ((splitEquiv _).symm_apply_apply _)).trans
    ((wreath n).symm_apply_apply u)

def missSplit (n : ℕ) : D (n+1) ≃ (W n × W n) ⊕ (D n × D n) where
  toFun w :=
    if h : (wreath n w.1).flip ≠ 1 then
      Sum.inl ((wreath n w.1).part 1, (wreath n w.1).part (-1))
    else
      let e := ((misses n _).mp w.2).resolve_left h
      Sum.inr (⟨_, e.1⟩, ⟨_, e.2⟩)
  invFun
    | .inl p => ⟨join n (-1) p.1 p.2, (misses n _).mpr (.inl (by change (-1 : ℤˣ) ≠ 1; decide))⟩
    | .inr p => ⟨join n 1 p.1.1 p.2.1, (misses n _).mpr (.inr (by
        simpa [join, splitEquiv] using And.intro p.1.2 p.2.2))⟩
  left_inv w := by
    apply Subtype.ext
    have e := joined n w.1
    by_cases h : (wreath n w.1).flip ≠ 1
    · dsimp only
      rw [dite_eq_left h]
      rw [(Int.units_eq_one_or _).resolve_left h] at e
      exact e
    · simp only [h, ↓reduceDIte]
      rw [not_not.mp h] at e
      exact e
  right_inv p := by
    cases p <;> simp [join, splitEquiv]

theorem derangements (n : ℕ) :
    Nat.card (D (n+1)) = Nat.card (W n)^2 + Nat.card (D n)^2 := by
  rw [Nat.card_congr (missSplit n), Nat.card_sum, Nat.card_prod, Nat.card_prod, sq, sq]

noncomputable def x (n : ℕ) : ℝ := 1 - (Nat.card (D n) : ℝ) / Nat.card (W n)

theorem exact_proportion (n : ℕ) :
    x n = (Nat.card {w : W n // ∃ v, move n w v = v} : ℝ) / Nat.card (W n) := by
  classical
  let : Fintype (W n) := Fintype.ofFinite (W n)
  have h : (fun w : W n => ∃ v, move n w v = v) = (fun w => ¬ Miss n w) := by
    funext w
    simp [Miss]
  rw [h, x, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  rw [Nat.cast_sub (Fintype.card_subtype_le _)]
  have hpos : (0:ℝ) < Fintype.card (W n) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem initial : x 0 = 1 := by
  have : IsEmpty (D 0) := ⟨fun w => w.2 PUnit.unit rfl⟩
  simp [x]

theorem recursion (n : ℕ) : x (n+1) = x n - x n ^ 2 / 2 := by
  have h : (Nat.card (W n) : ℝ) ≠ 0 := by rw [order]; positivity
  unfold x
  rw [derangements, Nat.card_congr (wreath n).toEquiv, card_fork]
  push_cast
  field_simp
  ring

theorem unit_interval (n : ℕ) : 0 < x n ∧ x n ≤ 1 := by
  induction n with
  | zero => rw [initial]; norm_num
  | succ n ih =>
    rw [recursion]
    constructor <;> nlinarith [ih.1, ih.2]

theorem reciprocal (n : ℕ) : 1 / x (n+1) = 1 / x n + 1 / (2 - x n) := by
  obtain ⟨hl,hu⟩ := unit_interval n
  have h := (unit_interval (n+1)).1
  have h' : 0 < 2 - x n := by linarith
  field_simp
  rw [recursion]
  ring

theorem bounds (n : ℕ) : 1 / ((n:ℝ)+1) ≤ x n ∧ x n ≤ 2 / ((n:ℝ)+2) := by
  have hr : ((n:ℝ)+2)/2 ≤ 1/x n ∧ 1/x n ≤ (n:ℝ)+1 := by
    induction n with
    | zero => norm_num [initial]
    | succ n ih =>
      obtain ⟨hl,hu⟩ := unit_interval n
      have he : 0 < 2-x n := by linarith
      have hb : 1/2 ≤ 1/(2-x n) := by rw [le_div_iff₀ he]; linarith
      have ht : 1/(2-x n) ≤ 1 := by rw [div_le_iff₀ he]; linarith
      rw [reciprocal, Nat.cast_succ]
      constructor <;> linarith [ih.1, ih.2]
  have hp := (unit_interval n).1
  rw [le_div_iff₀ hp, div_le_iff₀ hp] at hr
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> nlinarith [hr.1, hr.2]

theorem limit : Filter.Tendsto x Filter.atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ (2:ℝ)
      tendsto_natCast_atTop_atTop)) (fun i => (unit_interval i).1.le) (fun i => (bounds i).2)

theorem non_geometric (C r : ℝ) (h : 0 < r) (hr : r < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, C * r^n < x n := by
  have hl := tendsto_self_mul_const_pow_of_abs_lt_one (show |r| < 1 by rwa [abs_of_pos h])
  have he := (hl.add (tendsto_pow_atTop_nhds_zero_of_lt_one h.le hr)).const_mul C
  simp only [add_zero, mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  apply lt_of_lt_of_le _ (bounds n).1
  rw [lt_div_iff₀ (by positivity)]
  change C * ((n:ℝ)*r^n + r^n) < 1 at hn
  linarith

end EffectivePCFAndArborealGalois.FixedLeaves

#print axioms EffectivePCFAndArborealGalois.FixedLeaves.misses
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.joined
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.derangements
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.exact_proportion
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.initial
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.recursion
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.unit_interval
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.reciprocal
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.bounds
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.limit
#print axioms EffectivePCFAndArborealGalois.FixedLeaves.non_geometric
