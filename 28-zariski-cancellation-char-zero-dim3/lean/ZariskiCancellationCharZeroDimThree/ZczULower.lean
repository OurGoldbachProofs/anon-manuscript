import ZariskiCancellationCharZeroDimThree.ZczLBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A}

/-- Pulling out an invariant common factor commutes with every iterate. -/
theorem lower_iterate {p : A} {E : Derivation k A A} (hd : D p = 0)
    (hv : ∀ a, D a = p * E a) (a : A) (n : ℕ) :
    (D^[n]) a = p ^ n * (E^[n]) a := by
  induction n generalizing a with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, hv, lnd_iterate_mul_const D hd, ih,
      Function.iterate_succ_apply, pow_succ', mul_assoc]

/-- Divide a locally nilpotent derivation by a nonzero invariant common
factor. The two derivations have the same elementwise vanishing orders. -/
theorem lower_lnd [IsDomain A] (hD : IsLND D) {p : A} (hp : p ≠ 0)
    (hd : D p = 0) (hv : ∀ a, p ∣ D a) :
    ∃ E : Derivation k A A, IsLND E ∧ ∀ a, D a = p * E a := by
  choose u hu using hv
  let L : A →ₗ[k] A :=
    { toFun := u
      map_add' := by
        intro a b
        apply mul_left_cancel₀ hp
        rw [mul_add, ← hu, ← hu, ← hu, map_add]
      map_smul' := by
        intro r a
        change u (r • a) = r • u a
        apply mul_left_cancel₀ hp
        rw [mul_smul_comm, ← hu, ← hu, D.map_smul] }
  have hl : ∀ a b : A, L (a * b) = a • L b + b • L a := by
    intro a b
    change u (a * b) = a • u b + b • u a
    apply mul_left_cancel₀ hp
    rw [mul_add, mul_smul_comm, mul_smul_comm, ← hu, ← hu, ← hu, D.leibniz]
  let E := Derivation.mk' L hl
  have he : ∀ a, D a = p * E a := hu
  refine ⟨E, ?_, he⟩
  intro a
  obtain ⟨n, hn⟩ := hD a
  rw [lower_iterate hd he] at hn
  exact ⟨n, (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hp)⟩

end ZariskiCancellationCharZeroDimThree.Rees
