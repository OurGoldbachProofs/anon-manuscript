import ZariskiCancellationCharZeroDimThree.ZczKTangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k : Type} [CommRing k]

theorem tangentVia {R : Type} [CommRing R] [Algebra k R] (e : A k ≃ₐ[k] R) (i j l m n : R)
    (h : 2*e (x k)*i*e (z k) + e (x k)^2*l = 2*e (y k)*j+i+3*e (t k)^2*m) :
    ∃ D : Vec k R, D (e (x k)) = i ∧ D (e (y k)) = j ∧ D (e (z k)) = l ∧
      D (e (t k)) = m ∧ D (e (w k)) = n := by
  let v : Fin 4 → TrivSqZeroExt R R := fun a =>
    if a = 0 then jet (e (x k)) i else if a = 1 then -jet (e (z k)) l
    else if a = 2 then jet (e (y k)) j else jet (e (t k)) m
  have hv : MvPolynomial.aeval v (eqn k) = 0 := by
    apply (eval_zero k v).mpr
    exact jetEquation _ _ _ _ _ _ _ _ (by simpa using congrArg e (relation k)) h
  let f := Charts.cylPoint v hv (jet (e (w k)) n)
  have hf (a : Fin 4) : f (Charts.base (eqn k) a) = v a := Charts.cylPoint_base _ _ _ _
  have hw : f (w k) = jet (e (w k)) n := Charts.cylPoint_X _ _ _
  have hg : (TrivSqZeroExt.fstHom k R R).comp f = e.toAlgHom := by
    apply Charts.extCyl (h := eqn k) (R := R)
    · intro a
      change (f (Charts.base (eqn k) a)).fst = _
      rw [hf]
      fin_cases a
      · rfl
      · change (-jet (e (z k)) l).fst = e (Charts.base (eqn k) 1)
        rw [TrivSqZeroExt.fst_neg]
        change -e (-Charts.base (eqn k) 1) = _
        rw [map_neg,neg_neg]
      · rfl
      · rfl
    · change (f (w k)).fst = e (w k)
      rw [hw]
      rfl
  have he (a : R) : (f (e.symm a)).fst = a :=
    (AlgHom.congr_fun hg (e.symm a)).trans (e.apply_symm_apply a)
  let D := asDer (f.comp e.symm.toAlgHom) he
  have hd (a : A k) : D (e a) = (f a).snd := by
    change (f (e.symm (e a))).snd = _
    rw [e.symm_apply_apply]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, x, hf]; rfl
  · rw [hd, y, hf]; rfl
  · rw [hd, z, map_neg, hf]
    change (- -jet (e (z k)) l).snd = l
    rw [neg_neg]
    rfl
  · rw [hd, t, hf]; rfl
  · rw [hd, hw]; rfl

theorem tangent (i j l m n : A k)
    (h : 2*x k*i*z k + x k^2*l = 2*y k*j+i+3*t k^2*m) :
    ∃ D : Vec k (A k), D (x k) = i ∧ D (y k) = j ∧ D (z k) = l ∧
      D (t k) = m ∧ D (w k) = n :=
  by
    have hn := tangentVia (k := k) (R := A k) AlgEquiv.refl i j l m n (by simpa using h)
    simpa using hn

end

end ZariskiCancellationCharZeroDimThree.Cubic
