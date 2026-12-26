import AlgebraicLifting.GTheorem.Eliminate

/-! A shelling makes the face ring free over any system of linear parameters nonsingular on each facet. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

structure Shell (F N : T → Finset σ) (q : T → ℝ) : Prop where
  sub : ∀ t, N t ⊆ F t
  cover : ∀ S, (∃ t, S ⊆ F t) → ∃ t, N t ⊆ S ∧ S ⊆ F t
  down : ∀ t u, N t ⊆ F u → u ≠ t → q u < q t
  up : ∀ t u, F t \ N t ⊆ F u → u ≠ t → q t < q u

theorem word_cut (S : Finset σ) (w : Multiset σ) :
    cut (K := K) S (word w) = if w.toFinset ⊆ S then word w else 0 := by
  induction w using Multiset.induction_on with
  | empty => simp [word]
  | cons i w ih =>
    simp only [word_cons,map_mul,ih,cut_X,Multiset.toFinset_cons,insert_subset_iff]
    split_ifs <;> simp_all

theorem word_ne (w : Multiset σ) : word (K := K) w ≠ 0 := by
  induction w using Multiset.induction_on with
  | empty => simp [word]
  | cons i w ih => rw [word_cons]; exact mul_ne_zero (X_ne_zero _) ih

variable {F N : T → Finset σ} {q : T → ℝ}

theorem word_out {w : Multiset σ} (h : ¬ ∃ t, w.toFinset ⊆ F t) :
    word (K := K) w ∈ van F :=
  van_iff.mpr fun t => (word_cut _ _).trans (ite_eq_right fun ht => h ⟨t,ht⟩)

variable [Fintype T] (F N : T → Finset σ) (μ : ι → Poly σ K)

def comb (c : T → Poly ι K) : Poly σ K :=
  ∑ t, word (N t).val * bind₁ μ (c t)

def layer (k : ℕ) : Submodule K (Poly σ K) where
  carrier := {p | ∃ c : T → Poly ι K, (∀ t, (N t).card ≠ k → constantCoeff (c t) = 0) ∧
    ∀ u, cut (F u) p = cut (F u) (comb N μ c)}
  zero_mem' := ⟨fun _ => 0,by simp,by simp [comb]⟩
  add_mem' := by
    rintro p r ⟨c,hc,ec⟩ ⟨b,hb,eb⟩
    refine ⟨fun t => c t + b t,fun t ht => by rw [map_add,hc t ht,hb t ht,add_zero],fun t => ?_⟩
    rw [map_add,ec,eb,← map_add]
    simp only [comb,map_add,mul_add,sum_add_distrib]
  smul_mem' := by
    rintro a p ⟨c,hc,ec⟩
    refine ⟨fun t => C a*c t,fun t ht => by rw [map_mul,hc t ht,mul_zero],fun t => ?_⟩
    rw [map_smul,ec,← map_smul]
    simp only [comb,map_mul,bind₁_C_right,smul_eq_C_mul,mul_sum,mul_left_comm]

theorem layer_van (k : ℕ) {p : Poly σ K} (h : p ∈ van F) : p ∈ layer F N μ k :=
  ⟨fun _ => 0,by simp,by simp [comb,van_iff.mp h]⟩

theorem layer_self (t : T) :
    word (N t).val ∈ layer F N μ (N t).card := by
  refine ⟨fun u => if u = t then 1 else 0,?_,fun u => ?_⟩
  · intro u hu
    dsimp only
    rw [ite_eq_right (show u ≠ t from fun e => hu (e ▸ rfl)),map_zero]
  simp [comb,apply_ite]

theorem layer_param {k : ℕ} {p : Poly σ K} (h : p ∈ layer F N μ k) (i : ι) (j : ℕ) :
    μ i * p ∈ layer F N μ j := by
  obtain ⟨c,_,ec⟩ := h
  refine ⟨fun t => X i * c t,fun t _ => by simp,fun u => ?_⟩
  rw [map_mul,ec,← map_mul]
  simp only [comb,map_mul,bind₁_X_right,mul_sum,mul_left_comm]

end AlgebraicLifting.GTheorem
