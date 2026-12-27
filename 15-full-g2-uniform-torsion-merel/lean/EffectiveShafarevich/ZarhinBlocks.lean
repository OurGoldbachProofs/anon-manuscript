import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.ZarhinBlocks

/-! Four squares give a scaled orthogonal matrix. Its square need not
be scalar. The block congruence below is the pullback along the polarization. -/

def quat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem norm_identity (a b c d : ℤ) :
    (quat a b c d).transpose * quat a b c d =
      (a^2+b^2+c^2+d^2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem reverse_norm (a b c d : ℤ) :
    quat a b c d * (quat a b c d).transpose =
      (a^2+b^2+c^2+d^2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  have eq : (quat a b c d).transpose = quat a (-b) (-c) (-d) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quat]
  have h := norm_identity a (-b) (-c) (-d)
  rw [← eq, Matrix.transpose_transpose] at h
  simpa using h

theorem scaled_orthogonal (n : ℕ) :
    ∃ q : Matrix (Fin 4) (Fin 4) ℤ, q.transpose * q = (n : ℤ) • (1 : Matrix _ _ ℤ) ∧
      q * q.transpose = (n : ℤ) • (1 : Matrix _ _ ℤ) := by
  obtain ⟨a,b,c,d,eq⟩ := Nat.sum_four_squares n
  refine ⟨quat a b c d, ?_, ?_⟩ <;>
    rw [← eq] <;> push_cast
  · exact norm_identity _ _ _ _
  · exact reverse_norm _ _ _ _

theorem shear {ι : Type*} [Fintype ι] [DecidableEq ι] (q : Matrix ι ι ℤ) :
    let u := Matrix.fromBlocks 1 (-q) 0 1
    let b := Matrix.fromBlocks 1 q q.transpose (q.transpose * q + 1)
    u.transpose * b * u = 1 := by
  dsimp
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one]

theorem seven_missing :
    ∀ x y z : Fin 8, (x.val^2 + y.val^2 + z.val^2) % 8 ≠ 7 := by
  decide +kernel

theorem seven_impossible (x y z : ℕ) : x^2 + y^2 + z^2 ≠ 7 := by
  intro h
  apply seven_missing ⟨x % 8, Nat.mod_lt _ (by decide)⟩
    ⟨y % 8, Nat.mod_lt _ (by decide)⟩ ⟨z % 8, Nat.mod_lt _ (by decide)⟩
  have e := congrArg (fun n : ℕ => n % 8) h
  dsimp at e ⊢
  simpa [Nat.add_mod, Nat.pow_mod] using e

variable {A : Type*}

def HeightDuality (dual : A → A) (h : A → ℝ) : Prop :=
  ∀ a, h (dual a) = h a

def ZarhinPolarization (product : A → A) (good principal : A → Prop)
    (dimension : A → ℕ) : Prop :=
  ∀ a, good a → good (product a) ∧ principal (product a) ∧
    dimension (product a) = 8 * dimension a

def ProductHeight (dual product : A → A) (h : A → ℝ) : Prop :=
  ∀ a, h (product a) = 4 * h a + 4 * h (dual a)

theorem eightfold {dual product : A → A} {h : A → ℝ}
    (d : HeightDuality dual h) (add : ProductHeight dual product h) (a : A) :
    h (product a) = 8 * h a := by
  rw [add a, d a]
  ring

theorem divide_height {dual product : A → A} {h : A → ℝ}
    (d : HeightDuality dual h) (add : ProductHeight dual product h)
    {a : A} {B : ℝ} (bound : h (product a) ≤ B) : h a ≤ B / 8 := by
  rw [eightfold d add] at bound
  linarith

end EffectiveShafarevich.ZarhinBlocks

#print axioms EffectiveShafarevich.ZarhinBlocks.norm_identity
#print axioms EffectiveShafarevich.ZarhinBlocks.reverse_norm
#print axioms EffectiveShafarevich.ZarhinBlocks.scaled_orthogonal
#print axioms EffectiveShafarevich.ZarhinBlocks.shear
#print axioms EffectiveShafarevich.ZarhinBlocks.seven_missing
#print axioms EffectiveShafarevich.ZarhinBlocks.seven_impossible
#print axioms EffectiveShafarevich.ZarhinBlocks.eightfold
#print axioms EffectiveShafarevich.ZarhinBlocks.divide_height
