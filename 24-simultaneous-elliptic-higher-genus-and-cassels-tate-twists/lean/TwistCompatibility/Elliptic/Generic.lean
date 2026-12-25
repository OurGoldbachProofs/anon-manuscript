import TwistCompatibility.Elliptic.TwoOutput

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open Matrix hiding row J
open MvPolynomial
variable {k n : ℕ} {K : Type} [Field K] (P : Ports K n) (D : Data K k)
    (f z : Fin k → K)

abbrev Unknown (k n : ℕ) := Fin n ⊕ (Fin k × Fin 2)
abbrev Constraint (k : ℕ) := (Fin 2 ⊕ Fin 2) ⊕ (Fin k × Fin 2)

def pp (x : Unknown k n → K) : Fin n → K := fun i => x (.inl i)
def vv (x : Unknown k n → K) : Fin k → V K := fun i j => x (.inr (i,j))

def errorsAt (x : Unknown k n → K) : Constraint k → K := fun
  | .inl (.inl j) => (row D.e (vv x) - P.E (pp x)) j
  | .inl (.inr j) => (row f (vv x) - P.F (pp x)) j
  | .inr (i,j) => (D.C i (P.input D f (pp x) (vv x) i) -
      (A (D.s i) (D.e i) (z i)).mulVec (D.C i (vv x i))) j

def system : (Unknown k n → K) →ₗ[K] (Constraint k → K) where
  toFun := P.errorsAt D f z
  map_add' x y := by
    have p : pp (x+y) = pp x + pp y := rfl
    have v : vv (x+y) = vv x + vv y := rfl
    have h (l : Fin k → K) : row l (vv x + vv y) = row l (vv x) + row l (vv y) := by
      simp [row,smul_add,Finset.sum_add_distrib]
    funext j
    rcases j with (a|a)|⟨i,j⟩ <;>
      simp only [errorsAt,input,p,v,h,map_add,Pi.sub_apply,Pi.add_apply,smul_add,mulVec_add] <;> abel
  map_smul' r x := by
    have p : pp (r • x) = r • pp x := rfl
    have v : vv (r • x) = r • vv x := rfl
    have h (l : Fin k → K) : row l (r • vv x) = r • row l (vv x) := by
      simp [row,Finset.smul_sum,smul_comm _ r]
    funext j
    rcases j with (a|a)|⟨i,j⟩ <;>
      simp [errorsAt,input,p,v,h,smul_comm _ r,mulVec_smul,mul_sub,mul_add]
    fin_cases j <;> simp [mul_add]

theorem system_ker (hz : P.Good D f z) : LinearMap.ker (P.system D f z) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h : P.errorsAt D f z x = 0 := LinearMap.mem_ker.mp hx
  have ht := hz (pp x) (vv x) ⟨sub_eq_zero.mp (funext fun j =>
    congrFun h (.inl (.inl j))),sub_eq_zero.mp (funext fun j =>
    congrFun h (.inl (.inr j)))⟩ (fun i => sub_eq_zero.mp (funext fun j =>
    congrFun h (.inr (i,j))))
  change x = 0
  funext t
  rcases t with j|⟨i,j⟩
  · exact congrFun ht.2 j
  exact congrFun (congrFun ht.1 i) j

/-- Each column takes one standard input. Only the local graph terms
depend on the indeterminates. -/
def symbolic : Matrix (Constraint k) (Unknown k n) (MvPolynomial (Fin k) K) :=
  Matrix.of fun y a =>
    let x : Unknown k n → K := Pi.single a 1
    match y with
    | .inl j => C (P.errorsAt D f 0 x (.inl j))
    | .inr (i,j) => C (D.C i (P.input D f (pp x) (vv x) i) j) -
        ((A (C (D.s i)) (C (D.e i)) (X i)).mulVec (C ∘ D.C i (vv x i))) j

theorem specialize : (P.symbolic D f).map (eval z) = LinearMap.toMatrix' (P.system D f z) := by
  ext y a
  rw [LinearMap.toMatrix'_apply]
  rcases y with j|⟨i,j⟩
  · change eval z (C _) = _
    rw [eval_C]
    cases j <;> rfl
  · fin_cases j <;> simp [symbolic,system,errorsAt,A,J,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.one_apply]

abbrev RationalField (k : ℕ) (K : Type) [Field K] := FractionRing (MvPolynomial (Fin k) K)

theorem generic_injective (h : P.Avoid D f) :
    Function.Injective ((P.symbolic D f).map
      (algebraMap (MvPolynomial (Fin k) K) (RationalField k K))).mulVec := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (P.system_ker D f w hw)
  let B := (LinearMap.toMatrix' g).map (C (σ:=Fin k))
  let Y := P.symbolic D f
  have hi : (B * Y).map (eval w) = 1 := by
    rw [Matrix.map_mul,show B.map (eval w) = LinearMap.toMatrix' g by ext; simp [B],
      show Y.map (eval w) = _ from P.specialize D f w,← LinearMap.toMatrix'_comp,hg,
      LinearMap.toMatrix'_id]
  let φ := algebraMap (MvPolynomial (Fin k) K) (RationalField k K)
  have map_det' {L : Type} [Field L] (g : MvPolynomial (Fin k) K →+* L) :
      g (B * Y).det = ((B * Y).map g).det := g.map_det _
  have hd : ((B * Y).map φ).det ≠ 0 := by
    rw [← map_det',map_ne_zero_iff φ (IsFractionRing.injective _ _)]
    intro he
    have hc := congrArg (eval w) he
    rw [map_det',hi,det_one,map_zero] at hc
    exact one_ne_zero hc
  rw [Matrix.map_mul] at hd
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact congrArg (B.map φ).mulVec hxy

theorem rational_obstruction (Q : Ports (ZMod 2) 2) (B : Data (ZMod 2) k) (b : Fin k → ZMod 2)
    (hi : Q.Isotropic) (ht : ∀ a c, (Q.adjusted a c).regular)
    (x : Unknown k 2 → RationalField k (ZMod 2))
    (hx : ((Q.symbolic B b).map (algebraMap _ (RationalField k (ZMod 2)))).mulVec x = 0) :
    x = 0 := Q.generic_injective B b (Q.twoOutput B b hi ht) (hx.trans (mulVec_zero _).symm)

end TwistCompatibility.Elliptic.Ports
