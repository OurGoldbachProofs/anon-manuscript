module
public import QuarticDelPezzoFinalClosure.QdfInterfaces
public import QuarticDelPezzoFinalClosure.QdfPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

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

/-- Three generators modulo the Kummer image. The two non-pinned
generators have nonzero mutual pairing. -/
theorem three_generators (d : PrimaryPair A) (k : DescentData M S A)
    (a b c : S) (rad : ∀ t, d.form (k.obstruction a) (k.obstruction t) = 0)
    (bc : d.form (k.obstruction b) (k.obstruction c) ≠ 0)
    (span : ∀ s, ∃ i j l : Bool, k.obstruction s =
      (if i then k.obstruction a else 0) + (if j then k.obstruction b else 0) +
      (if l then k.obstruction c else 0)) :
    ∃ m, k.kappa m = a := by
  have cb : d.form (k.obstruction c) (k.obstruction b) ≠ 0 := by
    intro e
    have h := d.alternating (k.obstruction c + k.obstruction b)
    simp only [map_add,AddMonoidHom.add_apply,e,d.alternating,zero_add,add_zero] at h
    exact bc h
  apply descent_endpoint d k a rad
  intro s h
  obtain ⟨i,j,l,e⟩ := span s
  have hb := h b
  have hc := h c
  rw [e] at hb hc ⊢
  cases i <;> cases j <;> cases l <;>
    simp [map_add,rad,d.alternating,bc,cb] at hb hc ⊢

end Qdf
