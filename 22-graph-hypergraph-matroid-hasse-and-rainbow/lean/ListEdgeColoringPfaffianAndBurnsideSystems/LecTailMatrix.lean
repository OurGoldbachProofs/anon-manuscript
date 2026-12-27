import ListEdgeColoringPfaffianAndBurnsideSystems.LecTailPair
import ListEdgeColoringPfaffianAndBurnsideSystems.LecTailPolar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d)) (r : ℕ)

abbrev Big (m d r : ℕ) := MvPolynomial (Complete.Edge d) (MvPolynomial (Wide.Y m r) ℚ)

noncomputable def split (m d r : ℕ) :=
  (MvPolynomial.sumAlgEquiv ℚ (Complete.Edge d) (Wide.Y m r)).toRingHom

theorem split_old (e : Complete.Edge d) : split m d r (MvPolynomial.X (.inl e)) =
    MvPolynomial.X e := MvPolynomial.sumAlgEquiv_X_inl _ _ _ _

theorem split_new (e : Wide.Y m r) : split m d r (MvPolynomial.X (.inr e)) =
    MvPolynomial.C (MvPolynomial.X e) := MvPolynomial.sumAlgEquiv_X_inr _ _ _ _

theorem expand_matrix :
    (MvPolynomial.map (expand m r)).mapMatrix (joined J) =
      (split m d r).mapMatrix (Skew.graphMatrix J ℚ (Wide.flags J r)) := by
  rw [joined, Skew.graphMatrix,map_add,Skew.map_incidence,Skew.map_incidence,Skew.map_incidence]
  apply Matrix.ext
  intro i j
  simp only [Skew.incidence,Matrix.add_apply,Matrix.of_apply,Function.comp_apply,
    Fintype.sum_sum_type,MvPolynomial.map_X,MvPolynomial.map_C,Wide.target_left,Wide.target_right,
    split_old,split_new,expand,MvPolynomial.eval₂Hom_X',Skew.pairSystem]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_sum,Finset.mul_sum]
  split <;> simp_all

theorem expand_raw :
    MvPolynomial.map (expand m r) (series J) = split m d r
      (Skew.raw (Skew.graphMatrix J ℚ (Wide.flags J r))) := by
  rw [series,Skew.map_raw,Skew.map_raw,expand_matrix]

noncomputable def mass : ℚ :=
  ((series J ^ (d+r)).coeff (Sign.squarefree (Complete.Edge d))).coeff
    (r • Sign.squarefree (Fin m))

theorem identity :
    scale m ^ (d+r) * (Sign.pfaffian J ℚ (Wide.flags J r) ^ (d+r)).coeff
      (Sign.squarefree (Complete.Edge d ⊕ Wide.Y m r)) =
      mass J r * (r.factorial : ℚ) ^ m := by
  have he := congrArg (fun P : Big m d r =>
    ((P ^ (d+r)).coeff (Sign.squarefree (Complete.Edge d))).coeff
      (Sign.squarefree (Wide.Y m r))) (expand_raw J r)
  rw [← map_pow, MvPolynomial.coeff_map, polar, ← map_pow] at he
  have ht := Wide.squarefree_split
    (Skew.raw (Skew.graphMatrix J ℚ (Wide.flags J r)) ^ (d+r))
  change _ = (mass J r) * _
  rw [← show (Skew.raw (Skew.graphMatrix J ℚ (Wide.flags J r)) ^ (d+r)).coeff
      (Sign.squarefree (Complete.Edge d ⊕ Wide.Y m r)) =
        mass J r * (r.factorial : ℚ) ^ m from ht.trans he.symm]
  rw [Skew.raw_graph,mul_pow,show
      (2 ^ m * (m.factorial : MvPolynomial (Complete.Edge d ⊕ Wide.Y m r) ℚ)) =
        MvPolynomial.C (scale m) by simp [scale,map_ofNat],← map_pow,MvPolynomial.coeff_C_mul]

end Tail

end Lec
