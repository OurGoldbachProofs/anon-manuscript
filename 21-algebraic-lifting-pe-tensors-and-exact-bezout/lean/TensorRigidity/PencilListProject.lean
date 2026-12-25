import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K m n J : Type*} [Field K]

def letter (T : Matrix m (J → m) K) (w : Option J → m) : K :=
  T (w none) (w ∘ some)

/-- Each position is in the orbit of the first under the stabilizer. -/
def TransitiveSlots (T : Matrix m (J → m) K) : Prop :=
  ∀ j, ∃ σ : Equiv.Perm (Option J), σ none = j ∧
    ∀ w, letter T (w ∘ σ) = letter T w

variable [Fintype m] [Fintype J] [DecidableEq J]
open MvPolynomial

/-- Equality of forms as multivariate polynomials. -/
def HasForm (T : Matrix m (J → m) K) (v : m → K) : Prop :=
  ∑ w : Option J → m, C (letter T w) * ∏ i, X (w i) =
    ∑ a, C (v a) * (X a) ^ Fintype.card (Option J)

/-- Apply the same matrix to all positions, with the first flattening
displayed as a matrix product. -/
def allSlots (J : Type*) [Fintype J] [DecidableEq J] (P : Matrix n m K) :
    Matrix m (J → m) K →ₗ[K] Matrix n (J → n) K where
  toFun T := (P * T) * Matrix.of (fun (t : J → m) (u : J → n) => ∏ j, P (u j) (t j))
  map_add' T U := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' z T := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem slots_letter (P : Matrix n m K) (T : Matrix m (J → m) K) (u : Option J → n) :
    letter (allSlots J P T) u =
      ∑ w, letter T w * ∏ j, P (u j) (w j) := by
  change ((P * T) * Matrix.of (fun (t : J → m) (v : J → n) => ∏ j, P (v j) (t j)))
    (u none) (u ∘ some) = _
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option J => m)).symm
  rintro ⟨a,t⟩
  rw [Fintype.prod_option]
  change P (u none) a * T a t * (∏ j, P (u (some j)) (t j)) =
    T a t * (P (u none) a * (∏ j, P (u (some j)) (t j)))
  ring

theorem slots_transitive (P : Matrix n m K) (T : Matrix m (J → m) K)
    (h : TransitiveSlots T) : TransitiveSlots (allSlots J P T) := by
  intro j
  obtain ⟨σ, hσ, hw⟩ := h j
  refine ⟨σ, hσ, ?_⟩
  intro u
  rw [slots_letter, slots_letter, eq_comm]
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl m))
  intro w
  change _ = letter T (w ∘ σ) * ∏ l, P (u (σ l)) (w (σ l))
  rw [hw, Equiv.prod_comp σ (fun l => P (u l) (w l))]

variable [Fintype n]

theorem slots_rank (P : Matrix n m K) (T : Matrix m (J → m) K) :
    (allSlots J P T).rank ≤ T.rank :=
  (Matrix.rank_mul_le_left (P * T) _).trans (Matrix.rank_mul_le_right P T)

theorem substitute_form (P : Matrix n m K) (T : Matrix m (J → m) K) (v : m → K)
    (h : HasForm T v) :
    ∑ u : Option J → n, C (letter (allSlots J P T) u) * ∏ j, X (u j) =
      ∑ a, C (v a) * (∑ b, C (P b a) * X b) ^ Fintype.card (Option J) := by
  let y : m → MvPolynomial n K := fun a => ∑ b, C (P b a) * X b
  unfold HasForm at h
  have he := congrArg (eval₂Hom C y) h
  simp only [map_sum, map_mul, eval₂Hom_C, map_prod, eval₂Hom_X', map_pow] at he
  rw [← he]
  simp only [slots_letter, map_sum, map_mul, map_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro w
  unfold y
  rw [Fintype.prod_sum (κ := fun _ : Option J => n)
    (fun j b => C (P b (w j)) * X b), Finset.mul_sum]
  apply Fintype.sum_congr
  intro u
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem slots_form (P : Matrix n m K) (T : Matrix m (J → m) K) (v : m → K)
    (h : HasForm T v) {p e : ℕ} [ExpChar K p] [PerfectRing K p]
    (hd : Fintype.card (Option J) = p ^ e) :
    HasForm (allSlots J P T) ((P.map (iterateFrobeniusEquiv K p e)) *ᵥ v) := by
  unfold HasForm
  rw [substitute_form P T v h, hd]
  simp only [sum_pow_char_pow p e, mul_pow, Matrix.mulVec, dotProduct, Matrix.map_apply,
    iterateFrobeniusEquiv_def, map_sum, map_mul, map_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro b
  apply Fintype.sum_congr
  intro a
  ring

end TensorRigidity.Pencil
