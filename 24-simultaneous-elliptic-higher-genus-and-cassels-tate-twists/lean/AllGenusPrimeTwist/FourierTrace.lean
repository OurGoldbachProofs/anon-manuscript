import AllGenusPrimeTwist.PointCount
import AllGenusPrimeTwist.Diagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
open Matrix Finset
open scoped Classical
noncomputable section
namespace AllGenusPrimeTwist.Frequency
variable {K : Type} [Field K]
  {I J : Type} [Fintype I] [Fintype J] {n m : ℕ}

section
variable [CharP K 2]
local instance alg : Algebra (ZMod 2) K := ZMod.algebra K 2

def χ (x : K) : ℤ := if Algebra.trace (ZMod 2) K x = 0 then 1 else -1

@[simp] lemma χ_zero : χ (0 : K) = 1 := by simp [χ]

@[simp] lemma χ_abs (x : K) : |χ x| = 1 := by unfold χ; split <;> decide

lemma χ_add (x y : K) : χ (x+y) = χ x * χ y := by
  unfold χ
  rw [map_add]
  generalize Algebra.trace (ZMod 2) K x = a
  generalize Algebra.trace (ZMod 2) K y = b
  revert a b
  decide

variable [Fintype K]
lemma χ_sq (x : K) : χ (x^2) = χ x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  simp only [χ, h]

lemma roots {T : Type} (t : T → K) : ∃ u : T → K, ∀ i, u i ^ 2 = t i := by
  have h := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).surjective
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  exact ⟨fun i => (h (t i)).choose, fun i => (h (t i)).choose_spec⟩

lemma cancel_shift {X : Type} [AddCommGroup X] [Fintype X] (f : X → ℤ)
    (a : X) (h : ∀ x, f (x+a) = -f x) : ∑ x, f x = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight a) f
  simp only [Equiv.coe_addRight, h, sum_neg_distrib] at e
  omega

lemma flip (v : I → K) (hv : v ≠ 0) : ∃ a, χ (a ⬝ᵥ v) = -1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod 2) K 1
  refine ⟨Pi.single i (z / v i), ?_⟩
  simp [single_dotProduct, div_mul_cancel₀ _ hi, χ, hz]

lemma orth [DecidableEq I] (v : I → K) :
    ∑ a : I → K, χ (a ⬝ᵥ v) = if v = 0 then (Fintype.card K : ℤ)^Fintype.card I else 0 := by
  split
  · subst v; simp
  · rename_i h
    obtain ⟨a, ha⟩ := flip v h
    exact cancel_shift _ a fun x => by simp [add_dotProduct, χ_add, ha]

end
variable [Fintype K]
lemma ker_count [DecidableEq I] (M : Matrix J I K) :
    ∑ x : I → K, (if M *ᵥ x = 0 then (1 : ℤ) else 0) =
      (Fintype.card K : ℤ)^(Fintype.card I - M.rank) := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  have e : Fintype.card I - M.rank = Module.finrank K (LinearMap.ker M.mulVecLin) := by
    change Fintype.card I - Module.finrank K (LinearMap.range M.mulVecLin) = _
    omega
  rw [e, ← Nat.cast_pow, ← Module.card_eq_pow_finrank]
  simp [Fintype.card_subtype, LinearMap.mem_ker, sum_boole]

variable [CharP K 2]

variable [DecidableEq I] [DecidableEq J]

def bil (M : Matrix I I K) (f g : (I → K) → K) :=
  ∑ x, ∑ y, χ (y ⬝ᵥ (M *ᵥ x) + f x + g y)

lemma bil_zero (M : Matrix I I K) :
    bil M 0 0 = (Fintype.card K : ℤ)^(2*Fintype.card I - M.rank) := by
  have h := M.rank_le_card_width
  rw [show 2*Fintype.card I - M.rank = Fintype.card I - M.rank + Fintype.card I by omega,
    pow_add, ← ker_count, sum_mul]
  simp [bil, orth]

lemma bil_bound (M : Matrix I I K) (f g : (I → K) → K)
    (hg : ∀ x y, g (x+y) = g x + g y) :
    |bil M f g| ≤ bil M 0 0 := by
  let F := fun x y => χ (y ⬝ᵥ (M *ᵥ x) + f x + g y)
  by_cases he : ∃ a, ∀ y, χ (y ⬝ᵥ (M *ᵥ a) + g y) = 1
  · obtain ⟨a, ha⟩ := he
    rw [bil, ← Equiv.sum_comp (Equiv.addRight a)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    have e (y : I → K) : F (x+a) y = χ (y ⬝ᵥ (M *ᵥ x)) * χ (f (x+a)) := by
      unfold F
      rw [mulVec_add, dotProduct_add, show ∀ b c d e : K, b+c+d+e = b+d+(c+e) by
        intros; abel, χ_add, ha, mul_one, χ_add]
    change |∑ y, F (x+a) y| ≤ _
    simp only [e, ← sum_mul, abs_mul, χ_abs, mul_one, Pi.zero_apply, add_zero, orth]
    split <;> simp
  · push Not at he
    have e (x : I → K) : ∑ y, F x y = 0 := by
      obtain ⟨a, ha⟩ := he x
      have h : χ (a ⬝ᵥ (M *ᵥ x) + g a) = -1 := by
        have := χ_abs (a ⬝ᵥ (M *ᵥ x) + g a)
        rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at this
        exact this.resolve_left ha
      apply cancel_shift _ a
      intro y
      unfold F
      rw [add_dotProduct, hg, show ∀ b c d e z : K, b+c+d+(e+z) = b+d+e+(c+z) by
        intros; abel, χ_add, h, mul_neg_one]
    change |∑ x, ∑ y, F x y| ≤ _
    simp only [e, sum_const_zero, abs_zero, bil_zero]
    positivity

def gated (M : Matrix I I K) (C : Matrix J I K) (a b : J → K)
    (f g : (I → K) → K) (w : (I → K) → (I → K) → ℤ) :=
  ∑ x, ∑ y, if C *ᵥ x = a ∧ C *ᵥ y = b then
    w x y * χ (y ⬝ᵥ (M *ᵥ x) + f x + g y) else 0

def liftF (f : (I → K) → K) (b : J → K) (x : I ⊕ J → K) :=
  f (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ b

lemma splitSum {K : Type} [Fintype K] {R : Type} [AddCommMonoid R] (F : (I ⊕ J → K) → R) :
    ∑ x, F x = ∑ x : I → K, ∑ u : J → K, F (Sum.elim x u) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J K).symm F).symm

lemma splitDot {I J : Type} [Fintype I] [Fintype J] {K : Type} [Field K] (x y : I → K) (u v : J → K) :
    Sum.elim x u ⬝ᵥ Sum.elim y v = x ⬝ᵥ y + u ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma border (M : Matrix I I K) (C : Matrix J I K) (a b : J → K)
    (f g : (I → K) → K) :
    bil (fromBlocks M Cᵀ C 0) (liftF f b) (liftF g a) =
      (Fintype.card K : ℤ)^(2*Fintype.card J) * gated M C a b f g 1 := by
  unfold bil gated
  rw [splitSum (K := K) (I := I) (J := J), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [splitSum (K := K) (I := I) (J := J)]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e (u v : J → K) :
      Sum.elim y v ⬝ᵥ (fromBlocks M Cᵀ C 0 *ᵥ Sum.elim x u) +
      liftF f b (Sum.elim x u) + liftF g a (Sum.elim y v) =
      y ⬝ᵥ (M *ᵥ x) + f x + g y + u ⬝ᵥ (C *ᵥ y + b) + v ⬝ᵥ (C *ᵥ x + a) := by
    rw [fromBlocks_mulVec, splitDot]
    change y ⬝ᵥ (M *ᵥ x + Cᵀ *ᵥ u) + v ⬝ᵥ (C *ᵥ x + (0 : Matrix J J K) *ᵥ u) +
      (f x + u ⬝ᵥ b) + (g y + v ⬝ᵥ a) = _
    rw [zero_mulVec, add_zero, dotProduct_add, dotProduct_transpose_mulVec,
      dotProduct_add, dotProduct_add]
    abel
  simp only [e, χ_add, ← mul_sum, ← sum_mul, orth, Pi.one_apply, one_mul,
    two_mul, pow_add]
  have eq (z w : J → K) : z+w = 0 ↔ z = w := by
    rw [add_eq_zero_iff_eq_neg, show -w = w by ext; exact CharTwo.neg_eq _]
  simp only [eq]
  split_ifs <;> first | ring1 | tauto

lemma base_range {J : Type} [Fintype J] (M : Matrix I I K) (C : Matrix J I K) :
    (Fintype.card K : ℤ)^(Fintype.card I-C.rank) ≤ gated M C 0 0 0 0 1 ∧
    gated M C 0 0 0 0 1 ≤ (Fintype.card K : ℤ)^(2*(Fintype.card I-C.rank)) := by
  let F := fun (x y : I → K) => if C *ᵥ x = 0 ∧ C *ᵥ y = 0 then χ (y ⬝ᵥ (M *ᵥ x)) else 0
  have E : gated M C 0 0 0 0 1 = ∑ x, ∑ y, F x y := by simp [gated, F]
  rw [E, two_mul, pow_add, ← ker_count]
  constructor
  · rw [show (∑ y, if C *ᵥ y = 0 then (1 : ℤ) else 0) = ∑ y, F 0 y by simp [F]]
    apply single_le_sum (f := fun x => ∑ y, F x y) _ (mem_univ 0)
    intro x _
    by_cases h : ∀ a, C *ᵥ a = 0 → χ (a ⬝ᵥ (M *ᵥ x)) = 1
    · apply sum_nonneg
      intro y _
      unfold F
      split
      · rename_i hy; rw [h y hy.2]; decide
      · exact le_rfl
    push Not at h
    obtain ⟨a, ha, hn⟩ := h
    have he := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (χ_abs (a ⬝ᵥ (M *ᵥ x)))
    exact le_of_eq (cancel_shift (F x) a fun y => by
      simp [F, mulVec_add, ha, add_dotProduct, χ_add, he.resolve_left hn]; split <;> simp).symm
  · rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    unfold F
    split_ifs <;> have := χ_abs (y ⬝ᵥ (M *ᵥ x)) <;> grind

lemma border_value (M : Matrix I I K) (C : Matrix J I K) :
    (Fintype.card K : ℤ)^(2*Fintype.card J) * gated M C 0 0 0 0 1 =
    (Fintype.card K : ℤ)^(2*(Fintype.card I + Fintype.card J) -
      (fromBlocks M Cᵀ C 0).rank) := by
  have e : liftF (0 : (I → K) → K) (0 : J → K) = 0 := by ext; simp [liftF]
  rw [← border, e, bil_zero, Fintype.card_sum]

lemma ranks (M : Matrix I I K) (C : Matrix J I K) :
    2*C.rank ≤ (fromBlocks M Cᵀ C 0).rank ∧
    (fromBlocks M Cᵀ C 0).rank ≤ Fintype.card I + C.rank := by
  have h := (fromBlocks M Cᵀ C 0).rank_le_card_width
  rw [Fintype.card_sum] at h
  have hc := C.rank_le_card_width
  have hp : (1 : ℤ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have ht : 0 ≤ (Fintype.card K : ℤ)^(2*Fintype.card J) := by positivity
  obtain ⟨l,u⟩ := base_range M C
  have hl := mul_le_mul_of_nonneg_left l ht
  have hu := mul_le_mul_of_nonneg_left u ht
  rw [border_value, ← pow_add, pow_le_pow_iff_right₀ hp] at hl hu
  omega

lemma gated_bound (M : Matrix I I K) (C : Matrix J I K) (a b : J → K)
    (f g : (I → K) → K) (hg : ∀ x y, g (x+y) = g x + g y) :
    |gated M C a b f g 1| ≤ gated M C 0 0 0 0 1 := by
  have h := bil_bound (fromBlocks M Cᵀ C 0) (liftF f b) (liftF g a) (by
    intro x y
    unfold liftF
    rw [show (x+y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl,
      show (x+y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl, hg, add_dotProduct]
    abel)
  rw [border, bil_zero, Fintype.card_sum, ← border_value, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (Fintype.card K : ℤ)^(2*Fintype.card J))] at h
  exact le_of_mul_le_mul_left h (by positivity)

attribute [local instance] alg
lemma orth1 (v : K) : ∑ a, χ (a*v) = if v = 0 then (Fintype.card K : ℤ) else 0 := by
  split
  · subst v; simp
  · rename_i h
    obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod 2) K 1
    have e : χ (z/v*v) = -1 := by simp [χ, div_mul_cancel₀ _ h, hz]
    exact cancel_shift _ (z/v) fun x => by simp [add_mul, χ_add, e]

def mask (B : Matrix (Fin m) I K) (s : Finset (Fin m)) (x y : I → K) : ℤ :=
  if ∀ j ∈ s, (B *ᵥ x) j ≠ 0 ∨ (B *ᵥ y) j ≠ 0 then 1 else 0

lemma mask_bound (M : Matrix I I K) (C : Matrix J I K) (a b : J → K)
    (B : Matrix (Fin m) I K) (s : Finset (Fin m))
    (f g : (I → K) → K) (hg : ∀ x y, g (x+y) = g x + g y) :
    |gated M C a b f g (mask B s)| ≤ 2^s.card * gated M C 0 0 0 0 1 := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    rw [show mask B ∅ = 1 by ext; simp [mask], card_empty, pow_zero, one_mul]
    exact gated_bound M C a b f g hg
  | @insert j s hj ih =>
    let T := fun (p : (I → K) → K) (z : K) x => p x + z * (B *ᵥ x) j
    let H := fun z w => gated M C a b (T f z) (T g w) (mask B s)
    let q : ℤ := Fintype.card K
    have E : (∑ z, ∑ w, H z w) = q*q *
        (gated M C a b f g (mask B s) - gated M C a b f g (mask B (insert j s))) := by
      unfold H gated
      simp_rw [← sum_sub_distrib, mul_sum]
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hc : C *ᵥ x = a ∧ C *ᵥ y = b
      · simp only [ite_eq_left hc, T, χ_add, ← mul_sum, ← sum_mul, orth1]
        simp only [mask, forall_mem_insert, q]
        by_cases hx : (B *ᵥ x) j = 0 <;> by_cases hy : (B *ᵥ y) j = 0 <;>
          simp [hx, hy]
        ring_nf
      · simp [hc]
    have bound := ih f g hg
    have h : |∑ z, ∑ w, H z w| ≤ q*q * (2^s.card * gated M C 0 0 0 0 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_assoc]
      refine (sum_le_card_nsmul _ _ (q * (2^s.card * gated M C 0 0 0 0 1)) ?_).trans (by simp [q])
      intro z _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (sum_le_sum fun w _ => ih (T f z) (T g w) (by
        intro x y; simp [T, hg, mulVec_add, mul_add]; ring))
      simp [q]
    have hp : 0 < q*q := by unfold q; positivity
    rw [E, abs_mul, abs_of_pos hp] at h
    have h' := le_of_mul_le_mul_left h hp
    rw [card_insert_of_notMem hj, pow_succ]
    rw [abs_le] at bound h' ⊢
    constructor <;> linarith

end AllGenusPrimeTwist.Frequency
