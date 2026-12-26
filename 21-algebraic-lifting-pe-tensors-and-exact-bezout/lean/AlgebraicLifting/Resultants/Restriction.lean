import AlgebraicLifting.Resultants.HomogeneousSlices
import AlgebraicLifting.Resultants.Sylvester

/-! Restriction to a parametrized projective line remembers the point at infinity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial
variable {R : Type*} [CommRing R]

def pencil (u v : Fin 3 → R) : Form R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (v i))

theorem pencil_eval (u v : Fin 3 → R) (p : Form R) (t : R) :
    Polynomial.eval t (pencil u v p) = eval (t • u + v) p := by
  change Polynomial.evalRingHom t _ = _
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id R :=
    RingHom.ext fun _ => Polynomial.eval_C
  rw [pencil,map_eval₂Hom,h]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  rfl

theorem linear_product (a b : R) (p : Polynomial R) (n : ℕ) (hp : p.natDegree ≤ n) :
    let q := (Polynomial.X * Polynomial.C a + Polynomial.C b) * p
    q.natDegree ≤ n+1 ∧ q.coeff (n+1) = a * p.coeff n := by
  dsimp only
  constructor
  · apply Polynomial.natDegree_mul_le.trans
    rw [add_comm n]
    apply Nat.add_le_add _ hp
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C,add_zero]; exact Polynomial.natDegree_X_le)
    simp
  rw [add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_self _)),
    mul_zero,add_zero]

theorem pencil_clip (u v : Fin 3 → R) (p : Form R) (n : ℕ) :
    (pencil u v (clip n 0 p)).natDegree ≤ n ∧
      (pencil u v (clip n 0 p)).coeff n = eval u (clip n 0 p) := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [clip_hom (isHomogeneous_C _ c)]
    split_ifs with h
    · subst n
      simp [pencil]
    simp
  | add p q hp hq =>
    rw [clip_add,map_add,map_add,Polynomial.coeff_add,(hp n).2,(hq n).2]
    exact ⟨Polynomial.natDegree_add_le_of_degree_le (hp n).1 (hq n).1,rfl⟩
  | mul_X p i hp =>
    rw [mul_comm,clip_mul (isHomogeneous_X _ _), zero_add]
    cases n with
    | zero => simp [clip]
    | succ n =>
      have hclip : clip (n+1) 1 p = clip n 0 p := by simp [clip]
      rw [hclip,map_mul,map_mul,eval_X,pencil,eval₂Hom_X']
      have h := linear_product (u i) (v i) _ _ (hp n).1
      rw [← (hp n).2]
      exact h

theorem pencil_top (u v : Fin 3 → R) {p : Form R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (pencil u v p).natDegree ≤ n ∧ (pencil u v p).coeff n = eval u p := by
  simpa only [clip_hom hp,ite_eq_left (add_zero _)] using pencil_clip u v p n

theorem binary_pencil_iff {K : Type*} [Field K] [IsAlgClosed K] {a b : ℕ} (hab : 0 < a+b)
    {f g : Form K} (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (u v : Fin 3 → K) :
    sylvesterRes a b (pencil u v f) (pencil u v g) = 0 ↔
      (eval u f = 0 ∧ eval u g = 0) ∨
      ∃ t : K, eval (t • u + v) f = 0 ∧ eval (t • u + v) g = 0 := by
  obtain ⟨hd,hu⟩ := pencil_top u v hf
  obtain ⟨he,hv⟩ := pencil_top u v hg
  rw [sylvester_zero_iff hd he hab,hu,hv]
  simp only [pencil_eval]

end AlgebraicLifting.Resultants
