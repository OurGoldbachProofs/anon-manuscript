import CondensedDeep.BaseChange

noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace CondensedDeep

variable {w : ℕ → ℕ} {k : Prop} {A B G : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

theorem tensor_bijective {z : Terms ℤ →+ G} {u : Terms A →+ B}
    (hz : universal w k z) (hu : universal w k u) {f : B →+ G ⊗[ℤ] A}
    (hf : ∀ i a, f (u (Finsupp.single i a)) = z (Finsupp.single i 1) ⊗ₜ[ℤ] a) :
    Function.Bijective f := by
  obtain ⟨g,hg⟩ := reverse_coeff hz hu
  have left : Function.LeftInverse g f := by
    intro b
    obtain ⟨x,rfl⟩ := hu.1 b
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | single i a => rw [hf, hg]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  refine ⟨left.injective,?_⟩
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨m,rfl⟩ := hx
    obtain ⟨n,rfl⟩ := hy
    exact ⟨m+n,map_add _ _ _⟩
  | tmul x a =>
    obtain ⟨y,rfl⟩ := hz.1 x
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0,by rw [map_zero,map_zero,TensorProduct.zero_tmul]⟩
    | single i n =>
      refine ⟨u (Finsupp.single i (n • a)),?_⟩
      rw [hf, ← TensorProduct.smul_tmul, ← map_zsmul, Finsupp.smul_single,
        zsmul_eq_mul,mul_one,Int.cast_id]
    | add y z' hy hz' =>
      obtain ⟨m,hm⟩ := hy
      obtain ⟨n,hn⟩ := hz'
      exact ⟨m+n,by rw [map_add,hm,hn,map_add,TensorProduct.add_tmul]⟩

def change_coefficients {z : Terms ℤ →+ G} {u : Terms A →+ B}
    (hz : universal w k z) (hu : universal w k u) : B ≃+ G ⊗[ℤ] A :=
  AddEquiv.ofBijective _ (tensor_bijective hz hu (forward_coeff hz hu).choose_spec)

lemma transport_universal {u : Terms A →+ B} (hu : universal w k u) (e : B ≃+ G) :
    universal w k (e.toAddMonoidHom.comp u) := by
  refine ⟨e.surjective.comp hu.1,⟨?_,?_⟩,?_⟩
  · intro i a
    exact congrArg e (hu.2.1.1 i a)
  · intro hk a
    exact (congrArg e (hu.2.1.2 hk a)).trans (map_zero e)
  · intro X _ v h x hx
    exact hu.2.2 v h (e.injective ((show e (u x) = 0 from hx).trans (map_zero e).symm))

def ext_circle_discrete (hw : ∀ i, 2 ≤ w i) (A : Type) [AddCommGroup A] :
    Ext.{0} (Circle w) (disc A) 1 ≃+ (fraction w).range ⊗[ℤ] A :=
  change_coefficients (A := A) (w := w) (k := False) (B := Ext.{0} (Circle w) (disc A) 1) (G := (fraction w).range)
    (transport_universal (tower_universal hw ℤ) (ext_circle hw))
    (tower_universal hw A)

def ext_completion_discrete (hw : ∀ i, 2 ≤ w i) (A : Type) [AddCommGroup A] :
    Ext.{0} (Completion w) (disc A) 1 ≃+ (character w).range ⊗[ℤ] A :=
  change_coefficients (A := A) (w := w) (k := True) (B := Ext.{0} (Completion w) (disc A) 1) (G := (character w).range)
    (transport_universal (reduced_universal hw ℤ) (ext_completion hw))
    (reduced_universal hw A)

def ext_adic_discrete {p : ℕ} (hp : 2 ≤ p) (A : Type) [AddCommGroup A] :
    Ext.{0} (Adic p) (disc A) 1 ≃+ Primary p ⊗[ℤ] A :=
  ext_completion_discrete (w := fun _ => p) (fun _ => hp) A

def ext_profinite_discrete (A : Type) [AddCommGroup A] :
    Ext.{0} ProfiniteIntegers (disc A) 1 ≃+ RatModInt ⊗[ℤ] A :=
  change_coefficients (A := A) (w := factorialBase) (k := True) (B := Ext.{0} ProfiniteIntegers (disc A) 1) (G := RatModInt)
    (transport_universal (reduced_universal factorial_lower ℤ) ext_profinite_integers)
    (reduced_universal factorial_lower A)

def ext_adelic_quotient_discrete (A : Type) [AddCommGroup A] :
    Ext.{0} AdelicQuotient (disc A) 1 ≃+ ℚ ⊗[ℤ] A :=
  change_coefficients (A := A) (w := factorialBase) (k := False) (B := Ext.{0} AdelicQuotient (disc A) 1) (G := ℚ)
    (transport_universal (tower_universal factorial_lower ℤ) ext_adelic_quotient)
    (tower_universal factorial_lower A)

end CondensedDeep
