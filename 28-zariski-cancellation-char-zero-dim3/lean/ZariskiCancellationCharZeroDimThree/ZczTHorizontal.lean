import ZariskiCancellationCharZeroDimThree.ZczUDescend
import ZariskiCancellationCharZeroDimThree.ZczDRegular
import ZariskiCancellationCharZeroDimThree.ZczLInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
variable {D : Derivation k (Polynomial S) (Polynomial S)}

/-- A vector field fixing the indeterminate preserves every scalar fiber. -/
theorem fixed_fiber_derivative (hw : D Polynomial.X = 0) (c : k)
    (p : Polynomial S) (hp : Polynomial.eval (algebraMap k S c) p = 0) :
    Polynomial.eval (algebraMap k S c) (D p) = 0 := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hp)
  have hc : D (Polynomial.C (algebraMap k S c)) = 0 :=
    by rw [← Polynomial.algebraMap_apply, D.map_algebraMap]
  rw [D.leibniz, map_sub, hw, hc, sub_zero, smul_zero, add_zero, smul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul]

theorem horizontal_descend (hD : IsLND D) (hw : D Polynomial.X = 0) (c : k) :
    ∃ E : Derivation k S S, IsLND E ∧ ∀ p : Polynomial S,
      Polynomial.eval (algebraMap k S c) (D p) = E (Polynomial.eval (algebraMap k S c) p) := by
  let f := Polynomial.aevalTower (AlgHom.id k S) (algebraMap k S c)
  have hf : Function.Surjective f := fun a => ⟨Polynomial.C a, Polynomial.aevalTower_C _ _ _⟩
  exact descend_lnd hD f hf (fixed_fiber_derivative hw c)

/-- Testing every scalar fiber shows that the full polynomial derivative vanishes.
No extension of the invariant claim to arbitrary cylinder derivations is assumed. -/
theorem fixed_horizontal [IsDomain S] [CharZero k] (hD : IsLND D)
    (hw : D Polynomial.X = 0) {f : S} (hf : f ∈ ML k S) :
    D (Polynomial.C f) = 0 := by
  apply Danielewski.scalar_ext (k := k)
  intro c
  obtain ⟨E, hE, he⟩ := horizontal_descend hD hw (c : k)
  rw [Danielewski.scalar, he, Polynomial.eval_C, Polynomial.eval_zero]
  exact mem_ML.mp hf E hE

end

end ZariskiCancellationCharZeroDimThree.Rees
