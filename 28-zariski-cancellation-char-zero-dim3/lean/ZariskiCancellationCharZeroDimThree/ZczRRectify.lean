import ZariskiCancellationCharZeroDimThree.ZczRStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The inverse images of a,b,c under the polynomial substitution e,
evaluated at the ambient point v. The y-coordinate is unchanged. -/
noncomputable def resSubstitute
    (e : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k) (v : Fin 4 → R) :
    Fin 4 → R :=
  let f := (MvPolynomial.aeval ![v 0,v 2,v 3]).comp e
  ![f (MvPolynomial.X 0),v 1,f (MvPolynomial.X 1),f (MvPolynomial.X 2)]

theorem res_substitute_natural
    (e : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (f : R →ₐ[k] S) (v : Fin 4 → R) :
    resSubstitute e (fun i => f (v i)) = fun i => f (resSubstitute e v i) := by
  simp only [resSubstitute, AlgHom.comp_apply, res_map_tuple, res_map_eval]

theorem res_eval_substitute
    (e : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (v : Fin 4 → R) (P : MvPolynomial (Fin 3) k) :
    let w := resSubstitute e v
    MvPolynomial.aeval ![w 0,w 2,w 3] P = MvPolynomial.aeval ![v 0,v 2,v 3] (e P) := by
  let f := (MvPolynomial.aeval ![v 0,v 2,v 3]).comp e
  change MvPolynomial.aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)] P = f P
  have h : ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)] =
      (⇑f ∘ MvPolynomial.X) := res_triple_eta (⇑f ∘ MvPolynomial.X)
  rw [h, ← MvPolynomial.aeval_unique]

theorem res_substitute_valid
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : e (MvPolynomial.X 0) = MvPolynomial.X 0)
    (d : Polynomial k) (m : ℕ) (P Q : MvPolynomial (Fin 3) k) (hP : e P = Q)
    (v : Fin 4 → R) (hv : MvPolynomial.aeval v (resEquation d m Q) = 0) :
    MvPolynomial.aeval (resSubstitute e.toAlgHom v) (resEquation d m P) = 0 := by
  subst Q
  rw [res_equation_iff] at hv ⊢
  have hx : resSubstitute e.toAlgHom v 0 = v 0 := by
    change MvPolynomial.aeval ![v 0,v 2,v 3] (e (MvPolynomial.X 0)) = _
    rw [he, MvPolynomial.aeval_X]
    rfl
  rw [res_eval_substitute, hx]
  exact hv

theorem res_substitute_inverse
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) (v : Fin 4 → R) :
    resSubstitute e.toAlgHom (resSubstitute e.symm.toAlgHom v) = v := by
  let w := resSubstitute e.symm.toAlgHom v
  have h (i : Fin 3) :
      MvPolynomial.aeval ![w 0,w 2,w 3] (e.toAlgHom (MvPolynomial.X i)) = ![v 0,v 2,v 3] i := by
    rw [res_eval_substitute e.symm.toAlgHom v]
    change MvPolynomial.aeval _ (e.symm (e (MvPolynomial.X i))) = _
    rw [e.symm_apply_apply, MvPolynomial.aeval_X]
  change resSubstitute e.toAlgHom w = v
  unfold resSubstitute
  dsimp only [AlgHom.comp_apply]
  rw [h, h, h]
  exact res_tuple_eta v

/-- Ambient rectification over the x-line, without inverting d(x). -/
noncomputable def resRectifyEquiv
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : e (MvPolynomial.X 0) = MvPolynomial.X 0)
    (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k) :
    Charts.Hyp (resEquation d m P) ≃ₐ[k] Charts.Hyp (resEquation d m (e P)) :=
  residualPointEquiv _ _ (resSubstitute e.toAlgHom) (resSubstitute e.symm.toAlgHom)
    (res_substitute_valid e he d m P (e P) rfl)
    (res_substitute_valid e.symm (e.symm_apply_eq.mpr he.symm) d m (e P) P
      (e.symm_apply_apply _))
    (res_substitute_natural e.toAlgHom) (res_substitute_natural e.symm.toAlgHom)
    (fun v _ => res_substitute_inverse e v)
    (fun v _ => res_substitute_inverse e.symm v)

end ZariskiCancellationCharZeroDimThree
