import IntegerSumProductAdelicSystems.IspDilation
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def mult (x : ℚ × ℚ) := x.1 * x.2

noncomputable def signature (p : ℕ) (x : ℚ × ℚ) := padicValRat p x.1 + padicValRat p x.2

def regular (S : Finset (ℚ × ℚ)) := ∀ x ∈ S, x.1 ≠ 0 ∧ x.2 ≠ 0

def mass {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (P : Finset β) (cost : ℕ → ℕ) : ℕ :=
  ∑ z ∈ P, cost (S.filter fun x => f x = z).card

theorem mass_cauchy {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    S.card ^ 2 ≤ (S.image f).card * mass S f (S.image f) (· ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1 : ℕ))
    (fun z => (S.filter fun x => f x = z).card)
  have he : S.card = ∑ z ∈ S.image f, (S.filter fun x => f x = z).card :=
    Finset.card_eq_sum_card_fiberwise fun _ hx => Finset.mem_image_of_mem _ hx
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one,
    ← he, mass] using h

theorem prime_orthogonality {p : ℕ} (hp : p.Prime) (S : Finset (ℚ × ℚ)) (hs : regular S)
    (z : ℚ) :
    (S.filter fun x => mult x = z) =
      (S.filter fun x => signature p x = padicValRat p z).filter fun x => mult x = z := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨⟨h.1, by rw [← h.2]; exact (padicValRat.mul
    (hs x h.1).1 (hs x h.1).2).symm⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

noncomputable def valuationTree (cost : ℕ → ℕ) :
    List ℕ → Finset (ℚ × ℚ) → Finset ℚ → ℕ
  | [], S, P => mass S mult P cost
  | p :: ps, S, P =>
    ∑ j ∈ P.image (padicValRat p), valuationTree cost ps
      (S.filter fun x => signature p x = j) (P.filter fun z => padicValRat p z = j)

theorem valuation_tree_identity (cost : ℕ → ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (S : Finset (ℚ × ℚ)) (hs : regular S) (P : Finset ℚ) :
    valuationTree cost ps S P = mass S mult P cost := by
  induction ps generalizing S P with
  | nil => rfl
  | cons p ps ih =>
    rw [valuationTree]
    unfold mass
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
      (s := P) (g := padicValRat p) (t := P.image (padicValRat p))
      (fun _ hx => Finset.mem_image_of_mem _ hx)
      (fun z => cost (S.filter fun x => mult x = z).card))
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (fun q h => hp q (List.mem_cons_of_mem _ h)) _
      (fun x h => hs x (Finset.mem_filter.mp h).1)]
    unfold mass
    apply Finset.sum_congr rfl
    intro z hz
    rw [← (Finset.mem_filter.mp hz).2, ← prime_orthogonality (hp p (by simp)) S hs z]

theorem rational_tree_bounds (A B : Finset ℚ) (ha : (0 : ℚ) ∉ A) (hb : (0 : ℚ) ∉ B)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    let S := A ×ˢ B
    let P := S.image mult
    valuationTree (fun _ => 1) ps S P = P.card ∧
      (A.card * B.card) ^ 2 ≤ P.card * valuationTree (· ^ 2) ps S P := by
  have h : regular (A ×ˢ B) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
    exact ⟨fun e => ha (e ▸ h₁), fun e => hb (e ▸ h₂)⟩
  dsimp only
  rw [valuation_tree_identity _ ps hp _ h, valuation_tree_identity _ ps hp _ h,
    ← Finset.card_product]
  exact ⟨by simp [mass], mass_cauchy _ _⟩

end IntegerSumProductAdelicSystems
