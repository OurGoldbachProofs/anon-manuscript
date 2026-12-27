import IntegerSumProductAdelicSystems.IspDivisor
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem mem_pairs {α β : Type*} [DecidableEq β] {A B : Finset α} {f : α → α → β} {z : β} :
    z ∈ pairs A B f ↔ ∃ a ∈ A, ∃ b ∈ B, f a b = z := by
  simp only [pairs, Finset.mem_image, Prod.exists, Finset.mem_product]
  grind

noncomputable def foldImage {α : Type*} [DecidableEq α] (f : α → α → α) (u : α)
    (A : Finset α) : ℕ → Finset α
  | 0 => {u}
  | h + 1 => pairs A (foldImage f u A h) f

theorem transfer_fold {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → α → α) (g : β → β → β) (u : α) (v : β)
    (l : α → ℚ) (r : β → ℚ) (L : ℕ → α → ℚ) (R : β → ℚ)
    (initial : L 0 u = R v) (base : A.image l = B.image r)
    (step : ∀ n x y a b, l x = r a → L n y = R b → L (n+1) (f x y) = R (g a b))
    (h : ℕ) :
    (foldImage f u A h).image (L h) = (foldImage g v B h).image R := by
  induction h with
  | zero => simp [foldImage, initial]
  | succ n ih =>
    simp only [foldImage]
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_pairs.mp hw
      obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (base ▸ Finset.mem_image_of_mem l hx : l x ∈ B.image r)
      obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp (ih ▸ Finset.mem_image_of_mem (L n) hy : L n y ∈ _)
      exact Finset.mem_image.mpr ⟨_, mem_pairs.mpr ⟨a,ha,b,hb,rfl⟩, (step n x y a b ea.symm eb.symm).symm⟩
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hw
      obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (base.symm ▸ Finset.mem_image_of_mem r ha : r a ∈ A.image l)
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (ih.symm ▸ Finset.mem_image_of_mem R hb : R b ∈ _)
      exact Finset.mem_image.mpr ⟨_, mem_pairs.mpr ⟨x,hx,y,hy,rfl⟩, step n x y a b ex ey⟩

theorem common_denominator (A : Finset ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ B : Finset ℤ, A.image (d * ·) = B.image (fun z : ℤ => (z : ℚ)) := by
  let m := A.prod Rat.den
  have hp : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  refine ⟨m, by exact_mod_cast Nat.pos_of_ne_zero hp,
    A.image (fun q => ((m / q.den : ℕ) : ℤ) * q.num), ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro q hq
  have he : m / q.den * q.den = m := Nat.div_mul_cancel (Finset.dvd_prod_of_mem Rat.den hq)
  change (m : ℚ) * q = (↑(((m / q.den : ℕ) : ℤ) * q.num) : ℚ)
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num q, ← mul_assoc, ← Nat.cast_mul, he]

theorem dilation_card {d : ℚ} (hd : d ≠ 0) {A : Finset ℚ} {B : Finset ℤ}
    (he : A.image (d * ·) = B.image (fun z : ℤ => (z : ℚ))) : A.card = B.card := by
  have hi : Function.Injective (fun x : ℚ => d * x) := fun _ _ h => mul_left_cancel₀ hd h
  simpa only [Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ Rat.intCast_injective] using congrArg Finset.card he

theorem rational_integer_all_folds (A : Finset ℚ) :
    ∃ B : Finset ℤ, A.card = B.card ∧ ∀ h : ℕ,
      (foldImage (· + ·) 0 A h).card = (foldImage (· + ·) 0 B h).card ∧
      (foldImage (· * ·) 1 A h).card = (foldImage (· * ·) 1 B h).card := by
  obtain ⟨d, hd, B, he⟩ := common_denominator A
  refine ⟨B, dilation_card hd.ne' he, fun h => ⟨?_, ?_⟩⟩
  · apply dilation_card hd.ne'
    refine transfer_fold A B (· + ·) (· + ·) 0 0 (d * ·) Int.cast (fun _ x => d * x) Int.cast (by simp) he ?_ h
    intro n x y a b ha hb
    simp only [mul_add, Int.cast_add, ha, hb]
  · apply dilation_card (pow_ne_zero h hd.ne')
    refine transfer_fold A B (· * ·) (· * ·) 1 1 (d * ·) Int.cast (fun i x => d ^ i * x) Int.cast (by simp) he ?_ h
    intro n x y a b ha hb
    rw [Int.cast_mul, ← ha, ← hb, pow_succ]
    ring

end IntegerSumProductAdelicSystems
