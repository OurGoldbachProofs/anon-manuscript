import ZariskiCancellationCharZeroDimThree.ZczLChartDescent
import ZariskiCancellationCharZeroDimThree.ZczLFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} {B : Subalgebra k A}

/-- Divisibility on generators propagates to the entire algebra. -/
theorem lnd_common_divisor {f : A} {S : Set A} (hg : Algebra.adjoin k S = ⊤)
    (hs : ∀ y ∈ S, f ∣ D y) (x : A) : f ∣ D x := by
  have hx : x ∈ Algebra.adjoin k S := by rw [hg]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap r => rw [D.map_algebraMap]; exact dvd_zero _
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | mul x y _ _ hx hy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (hy.mul_left _) (hx.mul_left _)

theorem determinant_velocity {a b c d : A} (ha : D a = 0) (hd : D d = 0)
    (h : a * c - b * d = 1) :
    D b = a * (c * D b - b * D c) ∧ D c = d * (c * D b - b * D c) := by
  have hh := congrArg D h
  simp only [map_sub, D.leibniz, ha, hd, D.map_one_eq_zero, smul_eq_mul, mul_zero,
    add_zero, zero_add] at hh
  have he := sub_eq_zero.mp hh
  constructor
  · calc
      D b = (a * c - b * d) * D b := by rw [h, one_mul]
      _ = a * c * D b - b * (d * D b) := by ring
      _ = _ := by rw [← he]; ring
  · calc
      D c = (a * c - b * d) * D c := by rw [h, one_mul]
      _ = c * (a * D c) - b * d * D c := by ring
      _ = _ := by rw [he]; ring

variable [CharZero k] [IsDomain A] [CharZero A]

/-- On a determinant-one presentation, every nonzero locally nilpotent
derivation fixing B translates the second column at a rate in B itself. -/
theorem determinant_translation {a d : B} {b c : A} (hD : IsLND D) (hn : D ≠ 0)
    (hB : B ≤ lndKer D) (hp : Prime a) (hnd : ¬ a ∣ d)
    (h : (a : A) * c - b * (d : A) = 1)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤) :
    ∃ w : A, w ∈ B ∧ w ≠ 0 ∧ D b = (a : A) * w ∧ D c = (d : A) * w := by
  let w := c * D b - b * D c
  obtain ⟨hb, hc⟩ := determinant_velocity (D := D) (hB a.property) (hB d.property) h
  have hw : ∀ x, w ∣ D x := by
    apply lnd_common_divisor hg
    intro y hy
    rcases hy with hy | hy
    · rw [show D y = 0 from hB hy]
      exact dvd_zero _
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨_, hb.trans (mul_comm _ _)⟩
    · exact ⟨_, hc.trans (mul_comm _ _)⟩
  have hnw : w ≠ 0 := by
    intro hz
    apply hn
    apply Derivation.ext
    intro x
    have hx := hw x
    rw [hz, zero_dvd_iff] at hx
    exact hx
  have ha : (a : A) ≠ 0 := fun he => hp.ne_zero (Subtype.ext he)
  have hd : (d : A) ≠ 0 := fun he => hnd ((Subtype.ext he : d = 0) ▸ dvd_zero _)
  have hbk : D b ≠ 0 := hb ▸ mul_ne_zero ha hnw
  have hck : D c ≠ 0 := hc ▸ mul_ne_zero hd hnw
  refine ⟨w, ?_, hnw, hb, hc⟩
  rw [← determinant_kernel hB hp hnd hbk hck h hg]
  exact lnd_self_divides hD (hw w)

end ZariskiCancellationCharZeroDimThree
