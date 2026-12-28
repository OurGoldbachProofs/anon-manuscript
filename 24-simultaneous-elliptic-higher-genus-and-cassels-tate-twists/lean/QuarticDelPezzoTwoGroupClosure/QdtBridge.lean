module
public import QuarticDelPezzoTwoGroupClosure.QdtInterfaces
public import QuarticDelPezzoTwoGroupClosure.QdtPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {M S A : Type} [AddCommGroup M] [AddCommGroup S] [AddCommGroup A]

theorem uniform_bound (d : PrimaryPair A) :
    ∃ n : ℕ, ∀ x : A, (2^n : ℕ) • x = 0 := by
  classical
  let _ : Finite A := d.finite
  let _ := Fintype.ofFinite A
  choose f hf using d.primary
  refine ⟨Finset.univ.sup f,fun x => ?_⟩
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := f) (Finset.mem_univ x))
  rw [e,pow_add,mul_nsmul,hf,nsmul_zero]

theorem descent_endpoint (d : PrimaryPair A) (k : DescentData M S A)
    (a : S) (rad : ∀ t, d.form (k.obstruction a) (k.obstruction t) = 0)
    (cut : ∀ s, (∀ t, d.form (k.obstruction s) (k.obstruction t) = 0) →
      k.obstruction s = 0 ∨ k.obstruction s = k.obstruction a) :
    ∃ m, k.kappa m = a := by
  apply (k.exact a).mp
  apply no_singleton d.form (uniform_bound d) d.alternating d.leftFaithful _
    _ (image_tiny _ _ k.last a cut)
  refine ⟨(k.last _).mpr ⟨a,rfl⟩,?_⟩
  intro x h
  obtain ⟨t,rfl⟩ := (k.last x).mp h
  exact rad t

end Qdt
