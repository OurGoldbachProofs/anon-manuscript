import KugaSatakeCliffordLifting.KscClifford

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

def word (Q : QuadraticForm K V) (l : List V) := (l.map (ι Q)).prod

theorem wordAppend (l r : List V) : word Q (l++r) = word Q l * word Q r := by
  simp [word]

theorem wordHead (x : V) (l : List V) : word Q (x::l) = ι Q x * word Q l := rfl

variable (t : CliffordAlgebra Q →ₗ[K] K)

theorem moveVector (v : V) (l r : List V)
    (h : ∀ z : List V, z.length + 1 = l.length + r.length → t (word Q z) = 0) :
    t (word Q l * (ι Q v * word Q r)) =
      (-1:K)^r.length * t (word Q l * (word Q r * ι Q v)) := by
  induction r generalizing l with
  | nil => simp [word]
  | cons a r ih =>
    have hz := h (l++r) (by simp; omega)
    rw [wordAppend] at hz
    have e := ih (l++[a]) (fun z he => h z (by simp at he ⊢; omega))
    rw [wordAppend,show word Q [a] = ι Q a by simp [word]] at e
    rw [wordHead, ← mul_assoc (ι Q v),ι_mul_ι_comm, sub_mul, ← Algebra.smul_def, mul_sub,
      mul_smul_comm, map_sub,map_smul,hz,smul_zero,zero_sub, mul_assoc (ι Q a) (ι Q v),
      ← mul_assoc (word Q l),e,List.length_cons,pow_succ,mul_assoc (ι Q a) (word Q r),
      ← mul_assoc (word Q l)]
    ring

variable [CharZero K]

theorem cyclicVanish (ht : t 1 = 0) (hc : ∀ x y, t (x*y) = t (y*x))
    (n : ℕ) (l : List V) (hl : l.length = 2*n) : t (word Q l) = 0 := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact e.symm ▸ ht
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [List.length_cons] at hl
      have e := moveVector t a [] l (fun z hz => ih z (by simp at hz; omega))
      rw [show word Q [] = 1 from rfl, one_mul, one_mul, hc (word Q l),
        show l.length = 2*n+1 by omega, pow_succ,pow_mul,neg_one_sq,one_pow] at e
      rw [wordHead]
      linear_combination e/2

theorem vanishEven (ht : t 1 = 0) (hc : ∀ x y, t (x*y) = t (y*x)) (x : even Q) :
    t x.val = 0 := by
  have aux (y : CliffordAlgebra Q) (hy : y ∈ even Q) (l : List V) (n : ℕ)
      (hl : l.length = 2*n) : t (word Q l * y) = 0 := by
    induction y, hy using even_induction generalizing l n with
    | algebraMap r =>
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul,cyclicVanish t ht hc n l hl,smul_zero]
    | add a b _ _ ha hb => rw [mul_add,map_add,ha l n hl,hb l n hl,add_zero]
    | ι_mul_ι_mul a b y _ ih =>
      have e := ih (l++[a,b]) (n+1) (by simp; omega)
      rwa [wordAppend,show word Q [a,b] = ι Q a * ι Q b by simp [word],mul_assoc] at e
  simpa [word] using aux x.val x.property [] 0 rfl

end KugaSatakeCliffordLifting
