import KugaSatakeCliffordLifting.KscRotation
import KugaSatakeCliffordLifting.KscClassification
import KugaSatakeCliffordLifting.KscAverage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
  {n : ℕ} (D : Orthogonal Q n)

def sides : Fin (n+1) ⊕ Fin (n+1) → Module.End ℝ (CliffordAlgebra Q) :=
  Sum.elim (fun i => LinearMap.mulLeft ℝ (ι Q (D.b i)))
    (fun i => LinearMap.mulRight ℝ (ι Q (D.b i)))

def squares : Fin (n+1) ⊕ Fin (n+1) → ℝ :=
  Sum.elim (fun i => Q (D.b i)) (fun i => Q (D.b i))

theorem sidesSquared (i) (x : CliffordAlgebra Q) :
    sides D i (sides D i x) = squares D i • x := by
  cases i with
  | inl i =>
    change ι Q (D.b i) * (ι Q (D.b i) * x) = Q (D.b i) • x
    rw [← mul_assoc, ι_sq_scalar, Algebra.smul_def]
  | inr i =>
    change x * ι Q (D.b i) * ι Q (D.b i) = Q (D.b i) • x
    rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, Algebra.smul_def]

theorem sidesSwap (i j) : signsCommute (sides D i) (sides D j) := by
  rcases i with i|i <;> rcases j with j|j
  · by_cases e : i = j
    · subst j; exact .inl fun _ => rfl
    exact .inr fun x => ι_mul_ι_mul_of_isOrtho x (D.orth _ _ e)
  · exact .inl fun x => (mul_assoc _ _ _).symm
  · exact .inl fun x => mul_assoc _ _ _
  · by_cases e : i = j
    · subst j; exact .inl fun _ => rfl
    exact .inr fun x => mul_ι_mul_ι_of_isOrtho x (D.orth _ _ (Ne.symm e))

structure Adapted (D : Orthogonal Q n) (G : LinearMap.BilinForm ℝ (CliffordAlgebra Q)) : Prop where
  metric : PositiveMetric G
  left : ∀ i x y, G (ι Q (D.b i) * x) y = (|Q (D.b i)| / Q (D.b i)) * G x (ι Q (D.b i) * y)
  right : ∀ i x y, G (x * ι Q (D.b i)) y = (|Q (D.b i)| / Q (D.b i)) * G x (y * ι Q (D.b i))

theorem metricExists : ∃ G, Adapted D G := by
  let := Module.Finite.of_basis (bladeBasis Q D.b)
  have nz : ∀ i, squares D i ≠ 0 := by rintro (i|i) <;> exact D.regular i
  obtain ⟨G,h,s⟩ := averageAll (sides D) (squares D) (sidesSquared D) nz (sidesSwap D) Finset.univ
  have e (i) := signedAdjoint (sidesSquared D i) (nz i) (s i (Finset.mem_univ _))
  exact ⟨G,h,fun i => e (.inl i),fun i => e (.inr i)⟩

variable {D} {G : LinearMap.BilinForm ℝ (CliffordAlgebra Q)}

theorem traceGenerator (h : Adapted D G) (i) (x : CliffordAlgebra Q) :
    G 1 (ι Q (D.b i) * x) = G 1 (x * ι Q (D.b i)) := by
  have l := h.left i 1 x
  have r := h.right i 1 x
  rw [mul_one] at l
  rw [one_mul] at r
  exact mul_left_cancel₀ (div_ne_zero (abs_ne_zero.mpr (D.regular i)) (D.regular i))
    (l.symm.trans r)

theorem traceCyclic (h : Adapted D G) (x y : CliffordAlgebra Q) : G 1 (x*y) = G 1 (y*x) := by
  have hv (v : V) (w : CliffordAlgebra Q) : G 1 (ι Q v * w) = G 1 (w * ι Q v) := by
    rw [← D.b.sum_repr v]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, traceGenerator h]
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap r => rw [Algebra.commutes]
  | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
  | ι_mul x v ih => rw [mul_assoc, hv, mul_assoc, ih, mul_assoc]

structure Signature (p : Plane Q) (D : Orthogonal Q n) : Prop where
  signs : ∀ i, D.b i = p.u ∨ D.b i = p.v ∨
    (Q (D.b i) < 0 ∧ Q.IsOrtho p.u (D.b i) ∧ Q.IsOrtho p.v (D.b i))

theorem jSquare (p : Plane Q) :
    (bivector p).val * (bivector p).val = -1 := congrArg Subtype.val (complexSquare p)

theorem metricAdjoint {p : Plane Q} (sig : Signature p D) (h : Adapted D G) (v : V)
    (x y : CliffordAlgebra Q) :
    G (ι Q v * x) y = G x ((bivector p).val * ι Q v * (bivector p).val * y) := by
  have a (i) : G (ι Q (D.b i) * x) y =
      G x ((bivector p).val * ι Q (D.b i) * (bivector p).val * y) := by
    rw [h.left]
    rcases sig.signs i with e|e|⟨e,u,w⟩
    · rw [e,p.unitU,jU,neg_mul,vJ,neg_neg,abs_one,div_one,one_mul]
    · rw [e,p.unitV,jV,uJ,abs_one,div_one,one_mul]
    · rw [abs_of_neg e,neg_div,div_self e.ne,neg_one_mul,jFixed p _ u w,mul_assoc (ι Q _),
        jSquare,mul_neg_one,neg_mul,map_neg]
  rw [← D.b.sum_repr v]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    LinearMap.sum_apply, LinearMap.smul_apply, a]

end KugaSatakeCliffordLifting
