import ZariskiCancellationCharZeroDimThree.ZczVJoint
import ZariskiCancellationCharZeroDimThree.ZczVDerivatives

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k : Type} [Field k]
variable {D : Derivation k (Cubic.Three k) (Cubic.Three k)} {e : ℕ}

def chosenImage (D : Derivation k (Cubic.Three k) (Cubic.Three k)) (e : ℕ)
    (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e) (a : R k) : R k :=
  Classical.choose (h a)

theorem chosen_spec (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e)
    (a : R k) (u : kˣ) :
    atUnit k u (chosenImage D e h a) =
      (algebraMap k (Cubic.Three k) (u : k)) ^ e * D (atUnit k u a) :=
  Classical.choose_spec (h a) u

variable [CharZero k]

theorem chosen_add (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e)
    (a b : R k) : chosenImage D e h (a+b) = chosenImage D e h a + chosenImage D e h b := by
  apply atUnit_joint
  intro u
  simp only [map_add, chosen_spec, mul_add]

theorem chosen_smul (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e)
    (r : k) (a : R k) : chosenImage D e h (r • a) = r • chosenImage D e h a := by
  apply atUnit_joint
  intro u
  rw [chosen_spec, map_smul, Derivation.map_smul, map_smul, chosen_spec, mul_smul_comm]

theorem chosen_leibniz (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e)
    (a b : R k) : chosenImage D e h (a*b) =
      a • chosenImage D e h b + b • chosenImage D e h a := by
  apply atUnit_joint
  intro u
  simp only [smul_eq_mul, map_add, map_mul, chosen_spec, Derivation.leibniz]
  ring

def liftedDerivation (D : Derivation k (Cubic.Three k) (Cubic.Three k)) (e : ℕ)
    (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e) :
    Derivation k (R k) (R k) :=
  Derivation.mk' (R := k) (A := R k) (M := R k)
    { toFun := chosenImage D e h
      map_add' := chosen_add h
      map_smul' := chosen_smul h }
    (chosen_leibniz h)

theorem lifted_spec (h : ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e)
    (u : kˣ) (a : R k) :
    atUnit k u (liftedDerivation D e h a) =
      (algebraMap k (Cubic.Three k) (u : k)) ^ e * D (atUnit k u a) :=
  chosen_spec h a u

end ZariskiCancellationCharZeroDimThree.Rees
