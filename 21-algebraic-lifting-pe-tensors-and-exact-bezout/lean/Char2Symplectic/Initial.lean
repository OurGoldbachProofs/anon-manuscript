import Char2Symplectic.Determinants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve
open Matrix Polynomial
variable {ι K : Type} [Field K]

def term (T : Matrix ι ι K[X]) (n : ℕ) := T.map (fun p => p.coeff n)

def atPoint (T : Matrix ι ι K[X]) (a : K) := T.map (eval a)

theorem initial {α : Type} (v : α → K[X]) (hv : v ≠ 0) :
    ∃ (n : ℕ) (w : α → K[X]), v = (X : K[X])^n • w ∧ (∃ i, (w i).eval 0 ≠ 0) := by
  classical
  have h : ∃ n, ∃ i, (v i).coeff n ≠ 0 := by
    by_contra! h
    apply hv
    ext i n
    exact (h n i).trans (coeff_zero n).symm
  let n := Nat.find h
  have hd (i : α) : X ^ n ∣ v i :=
    X_pow_dvd_iff.mpr fun d hd => by
      by_contra hn
      exact Nat.find_min h hd ⟨i,hn⟩
  choose w hw using hd
  refine ⟨n,w,funext hw,?_⟩
  obtain ⟨i,hi⟩ := Nat.find_spec h
  refine ⟨i,?_⟩
  rw [← coeff_zero_eq_eval_zero,← coeff_X_pow_mul (w i) n 0,zero_add,← hw]
  exact hi

theorem firstTerm {T : Matrix ι ι K[X]} (ht : T ≠ 0) (hz : atPoint T 0 = 0) :
    ∃ (n : ℕ) (U : Matrix ι ι K[X]), 0 < n ∧ T = (X : K[X])^n • U ∧
      term T n = atPoint U 0 ∧ term T n ≠ 0 := by
  obtain ⟨n,w,hw,⟨⟨i,j⟩,h⟩⟩ := initial (fun p : ι × ι => T p.1 p.2)
    (by intro he; exact ht (Matrix.ext fun i j => congrFun he (i,j)))
  let U := Matrix.of fun i j => w (i,j)
  have hh : T = (X : K[X])^n • U := Matrix.ext fun i j => congrFun hw (i,j)
  have he : term T n = atPoint U 0 := by
    ext a b
    change (T a b).coeff n = eval 0 (U a b)
    rw [hh,Matrix.smul_apply,smul_eq_mul,← coeff_zero_eq_eval_zero,
      ← coeff_X_pow_mul (U a b) n 0,zero_add]
  have hn : atPoint U 0 ≠ 0 := fun e => h (congrArg (fun M => M i j) e)
  refine ⟨n,U,?_,hh,he,he.symm ▸ hn⟩
  by_contra! hle
  rw [Nat.eq_zero_of_le_zero hle,pow_zero,one_smul] at hh
  exact hn (hh ▸ hz)

variable [Fintype ι] [DecidableEq ι]

def fails (T : Matrix ι ι K[X]) (A : Matrix ι ι K) : Prop :=
  (C.mapMatrix A + T).det = 0

/-- Only the necessary singularity test, at all bases of the prescribed type. -/
def UniversalTest {F : Type} [Field F] (f : F →+* K) (B : Matrix ι ι K)
    (kind : Matrix ι ι K → Prop) (T : Matrix ι ι K[X]) : Prop :=
  ∀ A, kind A → (∀ a, (A + f a • B).det = 0) → fails T A

theorem primitive {T : Matrix ι ι K[X]} {A : Matrix ι ι K} (h : fails T A) :
    ∃ v, (C.mapMatrix A + T) *ᵥ v = 0 ∧ (fun i => eval 0 (v i)) ≠ 0 := by
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨n,w,rfl,i,hi⟩ := initial x hx
  refine ⟨w,?_,fun hz => hi (congrFun hz i)⟩
  rw [mulVec_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero)

theorem kernelTerms {A : Matrix ι ι K} {U : Matrix ι ι K[X]} {n : ℕ} (hn : 0 < n)
    {v : ι → K[X]} (hv : (C.mapMatrix A + (X : K[X])^n • U) *ᵥ v = 0) :
    A *ᵥ (fun i => eval 0 (v i)) = 0 ∧
    A *ᵥ (fun i => (v i).coeff n) + atPoint U 0 *ᵥ (fun i => eval 0 (v i)) = 0 := by
  rw [add_mulVec,smul_mulVec] at hv
  constructor
  · funext i
    have h := congrArg (eval 0) (congrFun hv i)
    simpa [Matrix.mulVec,dotProduct,eval_finsetSum,zero_pow hn.ne'] using h
  · funext i
    have h := congrArg (fun p : K[X] => p.coeff n) (congrFun hv i)
    have hc (p : K[X]) : (X ^ n * p).coeff n = p.eval 0 := by
      simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p n 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff_add,hc,Pi.zero_apply,
      coeff_zero] at h
    simpa only [atPoint,Matrix.map_apply,Matrix.mulVec,dotProduct,finsetSum_coeff,
      RingHom.mapMatrix_apply,coeff_C_mul,eval_finsetSum,eval_mul,Pi.add_apply,
      Pi.zero_apply] using h

theorem obstruction {T : Matrix ι ι K[X]} {A : Matrix ι ι K} {n : ℕ}
    {U : Matrix ι ι K[X]} (hn : 0 < n) (ht : T = (X : K[X])^n • U)
    (he : term T n = atPoint U 0) (hf : fails T A) :
    ∃ v w, v ≠ 0 ∧ A *ᵥ v = 0 ∧ A *ᵥ w + term T n *ᵥ v = 0 := by
  obtain ⟨v,hv,h⟩ := primitive hf
  rw [ht] at hv
  rw [he]
  exact ⟨_,_,h,kernelTerms hn hv⟩

omit [Fintype ι] [DecidableEq ι] in
theorem nonconstant {T : Matrix ι ι K[X]} {B : Matrix ι ι K} (hb : B ≠ 0)
    (h : atPoint T 1 = B) : T ≠ 0 := by
  intro he
  apply hb
  rw [← h,he]
  ext; simp [atPoint]

end Char2Symplectic.Curve
