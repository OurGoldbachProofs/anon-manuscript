import ZariskiCancellationCharZeroDimThree.ZczKInduction
import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [CommRing k]

abbrev P := MvPolynomial (Fin 4) k
def par : Fin 4 → A k := fun i =>
  if i = 0 then x k else if i = 1 then y k else if i = 2 then t k else w k

def ev : P k →ₐ[k] A k := MvPolynomial.aeval (par k)

@[simp] theorem evX (i : Fin 4) : ev k (MvPolynomial.X i) = par k i :=
  MvPolynomial.aeval_X _ _

theorem numerator (f : A k) : ∃ n : ℕ, ∃ p : P k, ev k p = x k^n * f := by
  apply induction (fun a => ∃ n : ℕ, ∃ p : P k, ev k p = x k^n * a)
  · intro a
    exact ⟨0, algebraMap k _ a, by rw [AlgHom.commutes, pow_zero, one_mul]⟩
  · rintro a b ⟨m,p,hp⟩ ⟨n,q,hq⟩
    refine ⟨m+n, MvPolynomial.X 0^n*p+MvPolynomial.X 0^m*q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, evX, hp, hq, pow_add]
    change x k^n*(x k^m*a)+x k^m*(x k^n*b) = _
    ring
  · rintro a b ⟨m,p,hp⟩ ⟨n,q,hq⟩
    exact ⟨m+n,p*q, by rw [map_mul,hp,hq,pow_add]; ring⟩
  · exact ⟨0,MvPolynomial.X 0,by rw [pow_zero, one_mul, evX]; rfl⟩
  · exact ⟨0,MvPolynomial.X 1,by rw [pow_zero, one_mul, evX]; rfl⟩
  · refine ⟨2,MvPolynomial.X 1^2 + MvPolynomial.X 0 + MvPolynomial.X 2^3,?_⟩
    rw [map_add, map_add, map_pow, map_pow, evX, evX, evX, relation]
    rfl
  · exact ⟨0,MvPolynomial.X 2,by rw [pow_zero, one_mul, evX]; rfl⟩
  · exact ⟨0,MvPolynomial.X 3,by rw [pow_zero, one_mul, evX]; rfl⟩

end

end ZariskiCancellationCharZeroDimThree.Cubic
