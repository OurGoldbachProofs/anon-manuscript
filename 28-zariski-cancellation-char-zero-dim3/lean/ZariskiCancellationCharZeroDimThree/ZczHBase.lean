import ZariskiCancellationCharZeroDimThree.ZczGCylinder
import ZariskiCancellationCharZeroDimThree.ZczACylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable (k : Type) [Field k]

abbrev A := Charts.Hyp (guptaEquation k 2)
def x : A k := Charts.coord (guptaEquation k 2) 0
def y : A k := Charts.coord (guptaEquation k 2) 1
def z : A k := Charts.coord (guptaEquation k 2) 2
def t : A k := Charts.coord (guptaEquation k 2) 3

theorem rel : x k ^ 2 * y k = z k ^ 4 + t k + t k ^ 6 :=
  (gupta_zero_iff (k := k) (R := A k) 2 (Charts.coord (guptaEquation k 2))).mp (Charts.vanishes _)

theorem inductionA (P : A k → Prop) (hC : ∀ c : k, P (algebraMap k _ c))
    (hx : P (x k)) (hy : P (y k)) (hz : P (z k)) (ht : P (t k))
    (hadd : ∀ a b, P a → P b → P (a+b)) (hmul : ∀ a b, P a → P b → P (a*b))
    (a : A k) : P a := by
  have hv : ∀ i, P (Charts.coord (guptaEquation k 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {guptaEquation k 2}) a
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; exact hC a
  | add _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb
  | mul_X _ i ha => rw [map_mul]; exact hmul _ _ ha (hv i)

variable {S : Type} [CommRing S] [Algebra k S]

def mkA (a b c d : S) (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) : A k →ₐ[k] S :=
  Charts.atPoint ![a,b,c,d] ((gupta_zero_iff 2 _).mpr h)

theorem extA {f g : A k →ₐ[k] S}
    (hx : f (x k) = g (x k)) (hy : f (y k) = g (y k))
    (hz : f (z k) = g (z k)) (ht : f (t k) = g (t k)) : f = g := by
  apply Charts.extHyp
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

@[simp] theorem mkA_x (a b c d : S) (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) :
    mkA k a b c d h (x k) = a :=
  Charts.atPoint_coord ![a,b,c,d] ((gupta_zero_iff 2 _).mpr h) 0

@[simp] theorem mkA_y (a b c d : S) (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) :
    mkA k a b c d h (y k) = b :=
  Charts.atPoint_coord ![a,b,c,d] ((gupta_zero_iff 2 _).mpr h) 1

@[simp] theorem mkA_z (a b c d : S) (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) :
    mkA k a b c d h (z k) = c :=
  Charts.atPoint_coord ![a,b,c,d] ((gupta_zero_iff 2 _).mpr h) 2

@[simp] theorem mkA_t (a b c d : S) (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) :
    mkA k a b c d h (t k) = d :=
  Charts.atPoint_coord ![a,b,c,d] ((gupta_zero_iff 2 _).mpr h) 3

variable [CharP k 2]

theorem domain : IsDomain (A k) := aeh_domain (guptaCylinder k 2)

def allOnes : A k →ₐ[k] k :=
  mkA k 1 1 1 1 (by
    have h : (1:k)+1 = 0 := by rw [one_add_one_eq_two]; exact CharP.cast_eq_zero k 2
    rw [one_pow, one_pow, one_pow, h, zero_add, one_mul])

theorem x_ne : x k ≠ 0 := by
  intro h
  have he := congrArg (allOnes k) h
  rw [allOnes, mkA_x, map_zero] at he
  exact one_ne_zero he

theorem y_ne : y k ≠ 0 := by
  intro h
  have he := congrArg (allOnes k) h
  rw [allOnes, mkA_y, map_zero] at he
  exact one_ne_zero he

theorem z_ne : z k ≠ 0 := by
  intro h
  have he := congrArg (allOnes k) h
  rw [allOnes, mkA_z, map_zero] at he
  exact one_ne_zero he

theorem t_ne : t k ≠ 0 := by
  intro h
  have he := congrArg (allOnes k) h
  rw [allOnes, mkA_t, map_zero] at he
  exact one_ne_zero he

end ZariskiCancellationCharZeroDimThree.Asanuma
