import CentralSimpleAlgebrasAndCubics.AlbertTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

open scoped TensorProduct
variable {F : Type*} [Field F] {a b c d : F}

/-- Anisotropy of the six-dimensional Albert form, in coordinates. -/
def Anisotropic (a b c d : F) : Prop :=
  ∀ x y z t u v : F, a*x^2 + b*y^2 - a*b*z^2 - c*t^2 - d*u^2 + c*d*v^2 = 0 →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0

theorem pure_zero_iff {p : Q a b} (hp : p.re = 0) :
    p = 0 ↔ p.imI = 0 ∧ p.imJ = 0 ∧ p.imK = 0 := by
  simp [QuaternionAlgebra.ext_iff, hp]

theorem anisotropic_iff :
    Anisotropic a b c d ↔
    ∀ (p : Q a b) (q : Q c d), p.re = 0 → q.re = 0 → square p = square q →
      p = 0 ∧ q = 0 := by
  constructor
  · intro h p q hp hq e
    rw [pure_zero_iff hp, pure_zero_iff hq, and_assoc, and_assoc]
    apply h
    unfold square at e
    linear_combination e
  · intro h x y z t u v e
    let p : Q a b := ⟨0,x,y,z⟩
    let q : Q c d := ⟨0,t,u,v⟩
    have he : square p = square q := by
      simp only [square, p, q]
      linear_combination e
    have hz := h p q rfl rfl he
    rw [pure_zero_iff (p := p) rfl, pure_zero_iff (p := q) rfl, and_assoc, and_assoc] at hz
    exact hz

theorem anisotropic_of_regular [NoZeroDivisors (Pair a b c d)] :
    Anisotropic a b c d := by
  refine anisotropic_iff.mpr ?_
  intro p q hp hq he
  have h := product hp hq
  rw [he, sub_self, map_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact (plus_zero hp hq).mp h
  · have e := (plus_zero hp (q := -q) (by simp [hq])).mp h
    simpa only [neg_eq_zero] using e

theorem two_unit (A : Type*) [Ring A] [Algebra F A] (h : (2 : F) ≠ 0) :
    IsUnit (2 : A) := by
  simpa [← one_add_one_eq_two] using (isUnit_iff_ne_zero.mpr h).map (algebraMap F A)

theorem tau_regular [NeZero (2 : F)] (h : Anisotropic a b c d)
    (v : Pair a b c d) (hv : tau a b c d v = -v) (hne : v ≠ 0) : IsUnit v := by
  obtain ⟨p,q,hp,hq,he⟩ := tuple_pure v
  rw [hv, sub_neg_eq_add, ← two_mul] at he
  have h₂ := two_unit (Pair a b c d) (NeZero.ne (2 : F))
  have hs : square p - square q ≠ 0 := by
    intro hsq
    have hz := anisotropic_iff.mp h p q hp hq (sub_eq_zero.mp hsq)
    exact hne (h₂.mul_right_eq_zero.mp (he.trans ((plus_zero hp hq).mpr hz)))
  have hunit : IsUnit (plus p q * plus p (-q)) := by
    rw [product hp hq]
    exact (isUnit_iff_ne_zero.mpr hs).map _
  have hvu := ((plus_commute hp hq).isUnit_mul_iff.mp hunit).1
  rw [← he] at hvu
  exact ((Nat.cast_commute 2 v |>.isUnit_mul_iff).mp (by simpa using hvu)).2

theorem regular_iff [NeZero (2 : F)] [IsSimpleRing (Pair a b c d)] :
    NoZeroDivisors (Pair a b c d) ↔ Anisotropic a b c d := by
  refine ⟨fun _ => anisotropic_of_regular, fun h => ?_⟩
  let _ := pairInvolution a b c d
  let i : Q a b := ⟨0,1,0,0⟩
  let j : Q a b := ⟨0,0,1,0⟩
  have hstar (p : Q a b) (hp : p.re = 0) :
      star (p ⊗ₜ[F] (1 : Q c d)) = -(p ⊗ₜ[F] (1 : Q c d)) := by
    have hu : star p = -p := by ext <;> simp [hp]
    exact (tau_pure p (1 : Q c d)).trans (by rw [star_one, hu, TensorProduct.neg_tmul])
  have hne (p : Q a b) (hp : p.re = 0) (hn : p ≠ 0) :
      (p ⊗ₜ[F] (1 : Q c d)) ≠ 0 := by
    intro hz
    exact hn (((plus_zero hp (q := (0 : Q c d)) rfl).mp (by simp [plus,hz])).1)
  refine skew_regular (two_unit _ (NeZero.ne (2 : F))) (tau_regular h)
    _ _ (hstar i rfl) (hstar j rfl) (hne i rfl ?_) (hne j rfl ?_) ?_
  · simp [i, QuaternionAlgebra.ext_iff]
  · simp [j, QuaternionAlgebra.ext_iff]
  · have eq : j*i = -(i*j) := by ext <;> simp [i,j]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      eq, TensorProduct.neg_tmul]


def Isotropic (a b c d : F) : Prop :=
  ∃ x y z t u v : F, a*x^2 + b*y^2 - a*b*z^2 - c*t^2 - d*u^2 + c*d*v^2 = 0 ∧
    ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0)

theorem isotropic_iff : Isotropic a b c d ↔ ¬ Anisotropic a b c d := by
  simp only [Isotropic, Anisotropic, not_forall, exists_prop]

def Singular (A : Type*) [Ring A] : Prop :=
  ∃ x y : A, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0

theorem singular_iff {A : Type*} [Ring A] : Singular A ↔ ¬ NoZeroDivisors A := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩ h0
    exact (mul_eq_zero.mp h).elim hx hy
  · intro h
    by_contra he
    unfold Singular at he
    push Not at he
    apply h
    constructor
    intro x y hxy
    by_contra! hn
    exact he x y hn.1 hn.2 hxy

theorem zero_divisor_iff [NeZero (2 : F)] [IsSimpleRing (Pair a b c d)] :
    Singular (Pair a b c d) ↔ Isotropic a b c d := by
  rw [singular_iff, regular_iff, isotropic_iff]

end Albert
end CentralSimpleAlgebrasAndCubics

