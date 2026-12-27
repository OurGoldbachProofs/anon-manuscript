import QuadraticFormsAndSpinorGenera.Pfister

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

/-- A level is the minimum length of a representation of −1. -/
def NegOne (K : Type u) [Field K] (n : ℕ) : Prop :=
  ∃ x : Fin n → K, ∑ i, x i ^ 2 = -1

def IsLevel (K : Type u) [Field K] (n : ℕ) : Prop :=
  NegOne K n ∧ ∀ m, NegOne K m → n ≤ m

theorem NegOne.mono {n m : ℕ} (h : NegOne K n) (hm : n ≤ m) : NegOne K m := by
  induction hm with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨Fin.cons (α := fun _ => K) 0 x, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hx]

theorem all_ones (n : ℕ) (i : Index n) :
    coeff (fun _ : Fin n => (-1 : Kˣ)) i = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Index n ⊕ Index n at i
    cases i with
    | inl j => exact ih j
    | inr j =>
      change ((-(-1 : Kˣ) * weight (fun _ : Fin n => (-1 : Kˣ)) j : Kˣ) : K) = 1
      rw [neg_neg, one_mul]
      exact ih j

theorem sum_of_squares (n : ℕ) (x : Index n → K) :
    form (fun _ : Fin n => (-1 : Kˣ)) x = ∑ i, x i ^ 2 := by
  simp only [form_apply, all_ones, one_mul]

theorem pad_isotropic {n k : ℕ} (h : NegOne K n) (hn : n < 2 ^ k) :
    ¬ (form (fun _ : Fin k => (-1 : Kˣ))).Anisotropic := by
  let m := 2 ^ k - 1
  have hc : Fintype.card (Index k) = m + 1 := by rw [card_index]; unfold m; omega
  have hm : n ≤ m := by unfold m; omega
  obtain ⟨x,hx⟩ := h.mono hm
  let y := Fin.cons (α := fun _ => K) 1 x
  let e := Fintype.equivFinOfCardEq hc
  intro ha
  have hz : (fun i => y (e i)) = 0 := by
    apply ha
    rw [sum_of_squares, e.sum_comp (fun i => y i ^ 2), Fin.sum_univ_succ]
    simp [y,hx]
  have hh := congrFun hz (e.symm 0)
  simp [y] at hh

variable [NeZero (2 : K)]

theorem level_halving {n k : ℕ} (h : NegOne K n) (hn : n < 2 ^ (k + 1)) :
    NegOne K (2 ^ k) := by
  have hs := isotropic_factor (fun _ : Fin (k+1) => (-1 : Kˣ)) (pad_isotropic h hn)
  obtain ⟨x,hx⟩ := (round _ (-1 : Kˣ).ne_zero).mpr hs
  let e := (Fintype.equivFinOfCardEq (card_index k)).symm
  refine ⟨fun i => x (e i), ?_⟩
  rw [e.sum_comp (fun i => x i ^ 2), ← sum_of_squares]
  exact hx

theorem level_power {n : ℕ} (h : IsLevel K n) : n = 2 ^ n.log2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := h.1
    simp at hx
  exact (h.2 _ (level_halving h.1 Nat.lt_log2_self)).antisymm (Nat.log2_self_le hn)

theorem stufe (h : ∃ n, NegOne K n) : ∃ k, IsLevel K (2 ^ k) := by
  classical
  have hs : IsLevel K (Nat.find h) := ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩
  exact ⟨(Nat.find h).log2, (level_power hs) ▸ hs⟩

theorem level_three_impossible : ¬ IsLevel K 3 := by
  intro h
  exact (by decide +kernel : (3 : ℕ) ≠ 2 ^ Nat.log2 3) (level_power h)

end
end Pfister
end QuadraticFormsAndSpinorGenera
