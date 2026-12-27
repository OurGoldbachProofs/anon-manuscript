import AlonTarsiAndRotaBasisSystems.AtrBridge
import AlonTarsiAndRotaBasisSystems.AtrParity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

variable {I R : Type*} [DecidableEq I] [Fintype I] [CommRing R]

/-- Slot-dependent linear operators act before taking the output determinant. -/
def routed (T : I → I → Matrix I I R) (B : I → Matrix I I R) (σ : I → Equiv.Perm I)
    (j : I) : Matrix I I R := Matrix.of fun k i => (T i j * B i) k (σ i j)

def slice (T : I → I → Matrix I I R) (ρ : I → Equiv.Perm I) (i : I) : Matrix I I R :=
  Matrix.of fun j k => T i j (ρ j i) k

noncomputable def contraction (T : I → I → Matrix I I R) : R :=
  ∑ ρ : I → Equiv.Perm I, (∏ j, ((Equiv.Perm.sign (ρ j) : ℤ) : R)) *
    ∏ i, (slice T ρ i).det

noncomputable def routedSum (T : I → I → Matrix I I R) (B : I → Matrix I I R) : R :=
  ∑ σ : I → Equiv.Perm I, (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : R)) *
    ∏ j, (routed T B σ j).det

theorem routed_identity (T : I → I → Matrix I I R) (B : I → Matrix I I R) :
    routedSum T B = contraction T * ∏ i, (B i).det := by
  unfold routedSum
  have ho (σ : I → Equiv.Perm I) := expand_det (routed T B σ)
  simp_rw [ho, Finset.mul_sum]
  rw [Finset.sum_comm, contraction, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← Matrix.det_mul]
  rw [expand_det (fun i => slice T ρ i * B i), Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (I → Equiv.Perm I)) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, Pi.inv_apply, Equiv.Perm.sign_inv, routed, Matrix.of_apply]
  rw [mul_left_comm, Finset.prod_comm (f := fun j i => (T i j * B i) (ρ j i) (σ i j))]
  congr 2
  refine Finset.prod_congr rfl fun i _ => Fintype.prod_equiv (σ i) _ _ fun j => ?_
  rw [show (σ i)⁻¹ (σ i j) = j from (σ i).symm_apply_apply j]
  rfl

/-- Two equal operator rows suffice to cancel, even if all other slots are unrelated.
Pairing directly works in characteristic two as well. -/
theorem two_free (T : I → I → Matrix I I R) (ho : Odd (Fintype.card I))
    {a b : I} (hab : a ≠ b) (ht : T a = T b) : contraction T = 0 := by
  let s := Equiv.swap a b
  let move := fun ρ : I → Equiv.Perm I => fun j => ρ j * s
  have hi (ρ : I → Equiv.Perm I) : move (move ρ) = ρ := by
    funext j
    simp [move, s, mul_assoc]
  have hf (ρ : I → Equiv.Perm I) : move ρ ≠ ρ := by
    intro he
    have : ρ a b = ρ a a := by
      simpa [move, s] using congrArg (fun f : I → Equiv.Perm I => f a a) he
    exact hab ((ρ a).injective this.symm)
  have hrow (i : I) : T i = T (s i) := by
    by_cases h : i = a
    · subst i; simp [s, ht]
    by_cases h' : i = b
    · subst i; simp [s, ht]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have hd (ρ : I → Equiv.Perm I) :
      ∏ i, (slice T (move ρ) i).det = ∏ i, (slice T ρ i).det := by
    refine Fintype.prod_equiv s _ _ fun i => congrArg Matrix.det ?_
    ext j k
    exact congrArg (fun t => t j (ρ j (s i)) k) (hrow i)
  refine Finset.sum_involution (fun ρ _ => move ρ) ?_
    (fun ρ _ _ => hf ρ) (fun _ _ => Finset.mem_univ _) (fun ρ _ => hi ρ)
  intro ρ _
  rw [hd]
  simp only [move, s, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ho.neg_one_pow]
  ring

/-- The alternating identity itself fails as a detector on every odd tuple,
regardless of dependencies, entries, or characteristic. -/
theorem alternating_odd (B : I → Matrix I I R) (ho : Odd (Fintype.card I))
    {a b : I} (hab : a ≠ b) : alternating B = 0 := by
  let T := fun (_ _ : I) => (1 : Matrix I I R)
  have hz := routed_identity T B
  rw [two_free T ho hab rfl, zero_mul] at hz
  simpa only [routedSum, routed, T, Matrix.one_mul, output, alternating] using hz

end Atr
