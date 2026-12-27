import TranscendentalK3AndEtaleBrauerObstructions.TkeVanish

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic
open MvPolynomial

variable {F : Type*} [Field F] {x y z : F}

def Base (x y z : F) : Prop := ¬ (x = 0 ∧ y = 0 ∧ z = 0)

theorem smooth [CharZero F] (h : Base x y z) :
    ¬ (dx x y z = 0 ∧ dy x y z = 0 ∧ dz x y z = 0) :=
  fun e => h (vanishJ e.1 e.2.1 e.2.2)

/-- Three principal and three mixed cofactors, up to sign. -/
def Small {R : Type*} [CommRing R] (a b c d e f : R) : Prop :=
  d^2-a*b = 0 ∧ e^2-a*c = 0 ∧ f^2-b*c = 0 ∧
  a*f-d*e = 0 ∧ b*e-d*f = 0 ∧ c*d-e*f = 0

set_option maxHeartbeats 1000000 in
theorem differential {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (a b c d e f : R) :
    D (disc a b c d e f) =
      D a*(f^2-b*c) + D b*(e^2-a*c) + D c*(d^2-a*b) +
      2*D d*(c*d-e*f) + 2*D e*(b*e-d*f) + 2*D f*(a*f-d*e) := by
  simp [disc,Derivation.leibniz,smul_eq_mul,show (2:R) = 1+1 by ring]
  ring

theorem rankOneKills {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (φ : R →+* F) {a b c d e f : R}
    (h : Small (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) :
    φ (D (disc a b c d e f)) = 0 := by
  obtain ⟨u,v,w,l,m,n⟩ := h
  rw [differential]
  simp only [map_add,map_mul,map_sub,map_pow,u,v,w,l,m,n,mul_zero,add_zero]

theorem notSmall [CharZero F] (h : Base x y z) :
    ¬ Small (qa x y z) (qb x y z) (qc x y z) (qd x y z) (qe x y z) (qf x y z) := by
  rintro ⟨u,v,w,_⟩
  exact h (vanishU ((minor_ab x y z).trans u) ((minor_ac x y z).trans v)
    ((minor_bc x y z).trans w))

def Slot {R : Type*} [CommRing R] (a b c u v w m t : R) : Prop :=
  IsUnit m ∧ IsUnit t ∧
   ((m = a ∧ t = u) ∨ (m = b ∧ t = u) ∨ (m = a ∧ t = v) ∨
    (m = c ∧ t = v) ∨ (m = b ∧ t = w) ∨ (m = c ∧ t = w))

def Chart (x y z m t : F) : Prop :=
  Slot (qa x y z) (qb x y z) (qc x y z) (ab x y z) (ac x y z) (bc x y z) m t

theorem coverage [CharZero F] (h : Base x y z) : ∃ m t, Chart x y z m t := by
  by_contra! miss
  have u (g : ab x y z ≠ 0) : qa x y z = 0 ∧ qb x y z = 0 := by
    constructor <;> by_contra e
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,.inl ⟨rfl,rfl⟩⟩
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,.inr (.inl ⟨rfl,rfl⟩)⟩
  have v (g : ac x y z ≠ 0) : qa x y z = 0 ∧ qc x y z = 0 := by
    constructor <;> by_contra e
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,
        .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  have w (g : bc x y z ≠ 0) : qb x y z = 0 ∧ qc x y z = 0 := by
    constructor <;> by_contra e
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,
        .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))⟩
    · exact miss _ _ ⟨isUnit_iff_ne_zero.mpr e,isUnit_iff_ne_zero.mpr g,
        .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩
  apply h
  by_cases a : qa x y z = 0
  · by_cases b : qb x y z = 0
    · by_cases c : qc x y z = 0
      · exact vanishD a b c
      have i : ac x y z = 0 := by by_contra e; exact c (v e).2
      have j : bc x y z = 0 := by by_contra e; exact c (w e).2
      exact vanishC a b (by simpa [minor_ac,a] using i) (by simpa [minor_bc,b] using j)
    have i : ab x y z = 0 := by by_contra e; exact b (u e).2
    have j : bc x y z = 0 := by by_contra e; exact b (w e).1
    by_cases k : ac x y z = 0
    · exact vanishU i k j
    have c := (v k).2
    exact vanishB a c (by simpa [minor_ab,a] using i) (by simpa [minor_bc,c] using j)
  have i : ab x y z = 0 := by by_contra e; exact a (u e).1
  have j : ac x y z = 0 := by by_contra e; exact a (v e).1
  by_cases k : bc x y z = 0
  · exact vanishU i j k
  obtain ⟨b,c⟩ := w k
  exact vanishA b c (by simpa [minor_ab,b] using i) (by simpa [minor_ac,c] using j)

end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
