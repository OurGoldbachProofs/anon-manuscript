module
public import BooleanFourierAndSunflowers.FlowerDecay

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


variable {β : Type*} [DecidableEq β] [Fintype α] [Fintype β]
variable {F : Finset (Finset α)} {κ w t c : ℕ}

/-- Independent colors on a subset and on its complement. -/
def splitDraw (S : Finset β) (X : Finset α) :
    {χ : α → β // draw S χ = X} ≃ (X → S) × (↥(Xᶜ) → ↥(Sᶜ)) where
  toFun χ :=
    (fun x => ⟨χ.val x, mem_draw.mp (by rw [χ.property]; exact x.property)⟩,
     fun x => ⟨χ.val x, mem_compl.mpr (fun h =>
       mem_compl.mp x.property ((congrArg (fun D => x.val ∈ D) χ.property).mp (mem_draw.mpr h)))⟩)
  invFun p := ⟨fun x => if h : x ∈ X then (p.1 ⟨x,h⟩).val
      else (p.2 ⟨x,mem_compl.mpr h⟩).val, by
    ext x
    rw [mem_draw]
    by_cases hx : x ∈ X
    · rw [dite_eq_left hx]
      exact iff_of_true (p.1 ⟨x,hx⟩).property hx
    · rw [dite_eq_right hx]
      exact iff_of_false (mem_compl.mp (p.2 ⟨x,mem_compl.mpr hx⟩).property) hx⟩
  left_inv χ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ X <;> simp [hx]
  right_inv p := by
    apply Prod.ext
    · funext x
      apply Subtype.ext
      simp [x.property]
    · funext x
      apply Subtype.ext
      simp [mem_compl.mp x.property]

theorem draw_fiber (S : Finset β) (X : Finset α) :
    #{χ : α → β | draw S χ = X} =
      (#S)^#X * (Fintype.card β - #S)^(Fintype.card α - #X) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (splitDraw S X)]
  simp

open scoped Classical in
/-- The exact numerator for independent sampling with inclusion probability 1/c.
The common denominator for all events on this space is c to the universe size. -/
def missWeight (F : Finset (Finset α)) (c : ℕ) : ℕ :=
  ∑ X ∈ univ.filter (Miss F), (c - 1)^(Fintype.card α - #X)

def row (i : Fin c) (t : ℕ) := univ.image fun j : Fin t => (i,j)

theorem row_card (i : Fin c) (t : ℕ) : #(row i t) = t := by
  have hinj : Function.Injective (fun j : Fin t => (i,j)) := fun _ _ he => congrArg Prod.snd he
  rw [row, card_image_of_injective _ hinj, card_fin]

@[simp] theorem mem_row {i : Fin c} {b : Fin c × Fin t} :
    b ∈ row i t ↔ b.1 = i := by
  rcases b with ⟨j,k⟩
  simp [row,eq_comm]

theorem row_misses (F : Finset (Finset α)) (i : Fin c) (t : ℕ) :
    #(misses F (row i t)) = missWeight F c * t^(Fintype.card α) := by
  classical
  let T := univ.filter (Miss F)
  have he : misses F (row i t) =
      (univ : Finset (α → Fin c × Fin t)).filter (fun χ => draw (row i t) χ ∈ T) := by
    ext χ
    simp [T]
  rw [he,← sum_card_fiberwise_eq_card_filter,missWeight,sum_mul]
  apply sum_congr rfl
  intro X _
  rw [draw_fiber, row_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs : c*t - t = (c-1)*t := by rw [Nat.sub_mul, one_mul]
  rw [hs,mul_pow,← mul_assoc,mul_comm (t^#X),mul_assoc,← pow_add,
    Nat.add_sub_of_le (card_le_univ X)]

/-- Rao-type hitting inequality for the Bernoulli law of parameter 1/c.
An error tolerance a/b is allowed whenever b times w is at most a times 2^t. -/
theorem bernoulli_hitting (hu : Uniform F w) (hn : F.Nonempty) (h : Spread F κ)
    (hc : 1 ≤ c) (ht : 1 ≤ t) (hk : 64 * (c*t) ≤ κ) :
    2^t * missWeight F c ≤ w * c^(Fintype.card α) := by
  let i : Fin c := ⟨0,hc⟩
  have hk' : 64 * Fintype.card (Fin c × Fin t) ≤ κ := by simpa using hk
  have hh := hitting hu hn h hk' (row i t)
  rw [row_card, row_misses, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin,mul_pow,← mul_assoc,← mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.one_le_pow _ _ ht)

theorem hitting_tolerance (hu : Uniform F w) (hn : F.Nonempty) (h : Spread F κ)
    (hc : 1 ≤ c) (ht : 1 ≤ t) (hk : 64 * (c*t) ≤ κ)
    {a b : ℕ} (hab : b*w ≤ a*2^t) :
    b * missWeight F c ≤ a * c^(Fintype.card α) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.one_le_pow t 2 (by decide))
  calc
    _ = b * (2^t * missWeight F c) := by ring
    _ ≤ b * (w * c^(Fintype.card α)) :=
      Nat.mul_le_mul_left _ (bernoulli_hitting hu hn h hc ht hk)
    _ = b*w * c^(Fintype.card α) := by rw [mul_assoc]
    _ ≤ a*2^t * c^(Fintype.card α) := Nat.mul_le_mul_right _ hab
    _ = _ := by ring

end BooleanFourierAndSunflowers.Flower
