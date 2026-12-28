import LabuteMildnessAndTameGaloisSystems.LmtBoundarySplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

abbrev Slice (w : A → ℕ) (W : J → List A) (n : ℕ) :=
  {s : List A // Normal W s ∧ weight w s = n}

abbrev Shifted (w : A → ℕ) (W : J → List A) (n d : ℕ) :=
  {s : List A // Normal W s ∧ d + weight w s = n}

abbrev Rim (w : A → ℕ) (W : J → List A) (n : ℕ) :=
  {s : List A // Boundary W s ∧ weight w s = n}

abbrev EmptyAt (n : ℕ) := {_u : Unit // n = 0}

theorem slice_finite [Finite A] {w : A → ℕ} (hw : ∀ a, 0 < w a) (W : J → List A) (n : ℕ) :
    Finite (Slice w W n) :=
  ((finite_slice w hw n).subset (show {s | Normal W s ∧ weight w s = n} ⊆ _ from
    fun _ h => h.2.le)).to_subtype

theorem shifted_finite [Finite A] {w : A → ℕ} (hw : ∀ a, 0 < w a)
    (W : J → List A) (n d : ℕ) : Finite (Shifted w W n d) :=
  ((finite_slice w hw n).subset (show {s | Normal W s ∧ d + weight w s = n} ⊆ _ from
    fun _ h => (Nat.le_add_left _ _).trans h.2.le)).to_subtype

end LabuteMildnessAndTameGaloisSystems

end
