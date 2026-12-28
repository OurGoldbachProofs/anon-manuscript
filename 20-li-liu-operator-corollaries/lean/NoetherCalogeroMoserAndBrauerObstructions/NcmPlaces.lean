import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open MvPolynomial
variable {k E ι : Type*} [Field k] [Field E] [Algebra k E] (z : ι → E)


/-- A graph of specialization at the origin, with explicit denominators. -/
noncomputable def regularPairs (k : Type*) [Field k] [Algebra k E] : Subring (E × k) where
  carrier := {v | ∃ a b : MvPolynomial ι k, constantCoeff b ≠ 0 ∧
    aeval z a = v.1 * aeval z b ∧ constantCoeff a = v.2 * constantCoeff b}
  zero_mem' := ⟨0,1, by simp⟩
  one_mem' := ⟨1,1, by simp⟩
  add_mem' := by
    rintro v w ⟨a,b,hb,ha,ha'⟩ ⟨c,d,hd,hc,hc'⟩
    refine ⟨a*d+c*b,b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
    · simp only [map_add, map_mul, ha, hc, Prod.fst_add]; ring
    · simp only [map_add, map_mul, ha', hc', Prod.snd_add]; ring
  mul_mem' := by
    rintro v w ⟨a,b,hb,ha,ha'⟩ ⟨c,d,hd,hc,hc'⟩
    refine ⟨a*c,b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
    · simp only [map_mul, ha, hc, Prod.fst_mul]; ring
    · simp only [map_mul, ha', hc', Prod.snd_mul]; ring
  neg_mem' := by
    rintro v ⟨a,b,hb,ha,ha'⟩
    exact ⟨-a,b,hb, by simp [ha], by simp [ha']⟩

noncomputable def genericValue : regularPairs z k →+* E :=
  (RingHom.fst E k).comp (regularPairs z k).subtype

noncomputable def specialValue : regularPairs z k →+* k :=
  (RingHom.snd E k).comp (regularPairs z k).subtype

theorem specializes_nonzero (hz : AlgebraicIndependent k z) (r : regularPairs z k)
    (hr : specialValue z r ≠ 0) : genericValue z r ≠ 0 := by
  intro h
  obtain ⟨⟨e,s⟩,a,b,hb,ha,ha'⟩ := r
  change e = 0 at h
  change s ≠ 0 at hr
  change aeval z a = e * _ at ha
  rw [h, zero_mul] at ha
  have he : a = 0 := hz (ha.trans (map_zero _).symm)
  subst a
  rw [map_zero] at ha'
  exact (mul_ne_zero hr hb) ha'.symm

end NoetherCalogeroMoserAndBrauerObstructions
