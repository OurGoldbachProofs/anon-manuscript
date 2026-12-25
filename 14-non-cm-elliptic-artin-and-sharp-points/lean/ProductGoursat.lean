import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ProductGoursat

theorem card {A C B : Type} [AddGroup A] [AddGroup C] [AddGroup B]
    [Finite A] [Finite C] [Finite B] (u : A →+ C) (v : C →+ B)
    (he : u.range = v.ker) (hs : Function.Surjective v) :
    Nat.card C ≤ Nat.card A * Nat.card B := by
  rw [← AddSubgroup.card_ker_mul_card_of_surjective hs, ← he]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective _ u.rangeRestrict_surjective)

theorem filtration (k : ℕ) (C A : ℕ → Type)
    [∀ i, AddGroup (C i)] [∀ i, AddGroup (A i)]
    [∀ i, Finite (C i)] [∀ i, Finite (A i)]
    (u : ∀ i, A i →+ C (i+1)) (v : ∀ i, C (i+1) →+ C i)
    (he : ∀ i, (u i).range = (v i).ker) (hs : ∀ i, Function.Surjective (v i))
    (h0 : Nat.card (C 0) = 1) :
    Nat.card (C k) ≤ ∏ i ∈ Finset.range k, Nat.card (A i) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (card (u k) (v k) (he k) (hs k)).trans (Nat.mul_le_mul_left _ ih)

theorem exponent (s : ℝ) (hs : 7 ≤ s) :
    (s-6)/(6*s+4) ≤ (s-3)/48 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith only [hs, sq_nonneg (s-7)]

-- With order truncation T=X^(1/(12k)), the weighted Haar saving is
-- (s/k-(2k-1)/2)/(12k). A simple sufficient threshold is s >= 3k².
theorem orderExponent (s k : ℝ) (hk : 2 ≤ k) (hs : 3*k^2 ≤ s) :
    (s-6)/(6*s+4) ≤ (s/k-(2*k-1)/2)/(12*k) := by
  have h : 0 < k := by linarith
  have hp : 0 < s := by nlinarith only [hk, hs]
  apply le_trans (b := (1:ℝ)/6)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hn : 3*k ≤ s/k := by
      rw [le_div_iff₀ h]
      linarith
    linarith

theorem chainExponent (s k c : ℝ) (hs : 0 < s) (hk : 0 < k) (hc : 0 ≤ c) :
    let a := k / (2*(s + k*(1+c)))
    a*(s/k) = 1/2 - a*(1+c) ∧
    (a*(s/k) ≥ (s-6)/(6*s+4) ↔ (s-6)*k*(1+c) ≤ 2*s^2+8*s) := by
  dsimp
  have he : k / (2*(s+k*(1+c))) * (s/k) = s / (2*(s+k*(1+c))) := by
    field_simp
  rw [he]
  constructor
  · field_simp
    ring
  · rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> intro hp <;> linarith only [hp]

open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem triple (A B C : Submodule K V) (hV : finrank K V = 6)
    (ha : finrank K A = 4) (hb : finrank K B = 4) (hc : finrank K C = 4)
    (h : A ⊓ B ⊓ C = ⊥) :
    let X := B ⊓ C
    let Y := A ⊓ C
    let Z := A ⊓ B
    finrank K X = 2 ∧ finrank K Y = 2 ∧ finrank K Z = 2 ∧
      X ⊓ Y = ⊥ ∧ (X ⊔ Y) ⊓ Z = ⊥ ∧ (X ⊔ Y) ⊔ Z = ⊤ := by
  let X := B ⊓ C
  let Y := A ⊓ C
  let Z := A ⊓ B
  have hxy : X ⊓ Y = ⊥ := by
    rw [← h]
    dsimp [X,Y]
    simp [inf_comm, inf_left_comm]
  have hz : (X ⊔ Y) ⊓ Z = ⊥ := by
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf (le_refl Z)
      (show X ⊔ Y ≤ C from sup_le inf_le_right inf_le_right)).trans h.le)
  have t := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have u := Submodule.finrank_sup_add_finrank_inf_eq (X ⊔ Y) Z
  rw [hxy, finrank_bot] at t
  rw [hz, finrank_bot] at u
  have low (U W : Submodule K V) (e : finrank K U = 4) (f : finrank K W = 4) :
      2 ≤ finrank K (U ⊓ W : Submodule K V) := by
    have heq := Submodule.finrank_sup_add_finrank_inf_eq U W
    have := (U ⊔ W : Submodule K V).finrank_le
    omega
  have x : 2 ≤ finrank K X := low B C hb hc
  have y : 2 ≤ finrank K Y := low A C ha hc
  have z : 2 ≤ finrank K Z := low A B ha hb
  have cap := (X ⊔ Y ⊔ Z : Submodule K V).finrank_le
  have hx : finrank K X = 2 := by omega
  have hy : finrank K Y = 2 := by omega
  have hz2 : finrank K Z = 2 := by omega
  have eq : finrank K (X ⊔ Y ⊔ Z : Submodule K V) = finrank K V := by omega
  exact ⟨hx, hy, hz2, hxy, hz, Submodule.eq_top_of_finrank_eq eq⟩

end ProductGoursat

#print axioms ProductGoursat.card
#print axioms ProductGoursat.filtration
#print axioms ProductGoursat.exponent
#print axioms ProductGoursat.orderExponent
#print axioms ProductGoursat.chainExponent
#print axioms ProductGoursat.triple
