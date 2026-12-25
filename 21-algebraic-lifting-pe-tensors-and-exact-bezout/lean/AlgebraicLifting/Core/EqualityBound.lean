import AlgebraicLifting.Core.EqualityInterpolation
import AlgebraicLifting.Core.EqualityTower

/-! The interpolation formula realizes the exact family as a sparse
system to which the modular torus bound applies, including at equality. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open scoped Classical

variable {ι : Type} {h : ℕ}

def dilation [DecidableEq ι] (h : ℕ) (i j : ι) := if i = j then h else 0

def folded (h q : ℕ) : Option ι → ι →₀ ℕ
  | none => 0
  | some j => Finsupp.single j (h * q)

theorem weight_folded (h q : ℕ) (u : Option ι) :
    Finsupp.weight (fun _ => 1 : ι → ℕ) (folded h q u) ≤ h * q := by
  cases u <;> simp only [folded, map_zero, Nat.zero_le, Finsupp.weight_single, smul_eq_mul, mul_one, le_refl]

variable (F : Type) [Field F] [Fintype F] {K : Type} [DecidableEq ι]

theorem cast_folded [Field K] [Algebra F K] (u : Option ι) (j : ι) :
    ((folded h (Fintype.card F) u j : ℕ) : K) = 0 := by
  have hq : (Fintype.card F : K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap F K) (card_cast F)
  cases u <;> simp [folded, Finsupp.single_apply, hq, apply_ite Nat.cast]

theorem fold_support [Fintype K] (hh : h ∣ Fintype.card K - 1) (u : Tail ι h) (k : ι) (q : ℕ) :
    h * support K q u k ≡ 0 + folded h q u.1 k [MOD Fintype.card K - 1] := by
  rw [support, Pi.add_apply, Nat.left_distrib]
  refine Nat.ModEq.add ?_ ?_
  · rw [frequency, ← mul_assoc, step, Nat.mul_div_cancel' hh, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  · have he : h * offset q u.1 k = folded h q u.1 k := by
      cases u.1
      · simp [offset, folded]
      · simp only [offset, folded, Finsupp.single_apply, mul_ite, mul_zero]
    rw [he]

variable [Fintype ι] [Field K] [Fintype K] [Algebra F K]

def entry (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ) (i : ι) :
    Option ι → (ι → Tag K h) → K
  | none => fun a => -((D a i : K) * c F B r i)
  | some j => fun a => -((D a i : K) * R F B i j / (D a j : K) ^ Fintype.card F)

theorem original_equation (hh : h ∣ Fintype.card K - 1) (B : Matrix ι ι K) (r : ι → K)
    (D : (ι → Tag K h) → ι → Kˣ) (i : ι) (x : ι → Kˣ) :
    1 * characterValue (dilation 1 i) x +
      ∑ u : Tail ι h, coefficient (entry F B r D i u.1) u.2 *
        characterValue (support K (Fintype.card F) u) x =
      residual F B r (D (labels h x)) x i := by
  have hx : characterValue (dilation 1 i) x = (x i : K) := by
    simp [dilation, characterValue]
  rw [hx, one_mul, shifted_interpolate hh]
  simp only [entry, neg_mul, Finset.sum_neg_distrib, residual]
  ring

theorem bound (hh : h ∣ Fintype.card K - 1) (B : Matrix ι ι K) (r : ι → K)
    (D : (ι → Tag K h) → ι → Kˣ) :
    TranslateBounds (fun x : zeros F B r D => x.val) (pullPower (dilation h))
      ((h * Fintype.card F) ^ Fintype.card ι) := by
  let q := Fintype.card F
  have hp : 1 ≤ q := Fintype.card_pos
  have hdet : (Matrix.of fun i j : ι =>
      ((Finsupp.single i h : ι →₀ ℕ) j : K)).det ≠ 0 := by
    have he : (Matrix.of fun i j : ι => ((Finsupp.single i h : ι →₀ ℕ) j : K)) =
        Matrix.diagonal (fun _ => (h : K)) := by
      ext i j
      simp [Finsupp.single_apply, Matrix.diagonal_apply]
    rw [he, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => divisor_cast hh
  have he : (h * Fintype.card F) ^ Fintype.card ι = ∏ _ : ι, h * q := by simp [q]
  rw [he]
  refine modularTorusBound (dilation 1) (fun _ => support K q)
    (fun _ => 1) (fun i (u : Tail ι h) => coefficient (entry F B r D i u.1) u.2)
    (fun _ => one_ne_zero) (dilation h) (fun _ _ => 0) (fun i => Finsupp.single i h)
    (fun _ u => folded h q u.1) ?_ ?_ hdet (fun _ u j => cast_folded F u.1 j)
    (fun _ => 1) (fun _ => h * q) (fun _ => Nat.one_pos) ?_ ?_ _ Subtype.val_injective ?_
  · intro i k
    simp only [dilation, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, zero_add, Finsupp.single_apply]
    split <;> simp [Nat.ModEq]
  · intro i u k
    simp only [dilation, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact fold_support hh u k q
  · intro i
    simpa [Finsupp.weight_single] using Nat.mul_le_mul_left h hp
  · intro i u
    rw [one_mul]
    exact weight_folded h q u.1
  · intro x i
    exact (original_equation F hh B r D i x.val).trans (x.property i)

theorem rigid (hh : h ∣ Fintype.card K - 1) (B : Matrix ι ι K) (r : ι → K)
    (D : (ι → Tag K h) → ι → Kˣ) (hB : IsUnit B.det)
    (hD : ∀ a, labels h (D a) = a) (had : Admissible F B r h) (z : ι → Kˣ) :
    hits (fun x : zeros F B r D => x.val) (pullPower (dilation h)) z =
      (h * Fintype.card F) ^ Fintype.card ι :=
  (bound F hh B r D).rigid (total_size F B r D hh hB hD had) z

end AlgebraicLifting.Core.Equality
