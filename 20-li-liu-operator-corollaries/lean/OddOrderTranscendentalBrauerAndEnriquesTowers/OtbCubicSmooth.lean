import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamily
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Base
variable {K : Type*} [Field K]

/-- The value at a pole is represented by none. -/
def occurs : Option K → Prop
  | none => (1:K) ≠ 0
  | some T => ∃ a b : K, b^2=a^3+a ∧ a ≠ 0 ∧ T*a=a^2+10*a+1

theorem rational {T : Option ℚ} (h : occurs T) : T = none := by
  cases T with
  | none => rfl
  | some s =>
    obtain ⟨a,b,e,n,_⟩ := h
    exact (n (Descent.affine a b e).1).elim

def Branch (x : K) := x = 8 ∨ x = 10 ∨ x = 12

theorem ramification [CharZero K] {x y T : K} (e : y^2=x^3+x) (nx : x ≠ 0)
    (et : T*x=x^2+10*x+1) (d : y*(2*x+10-T)=0) : Branch T := by
  rcases mul_eq_zero.mp d with z|z
  · right; left
    apply mul_right_cancel₀ nx
    rw [et]
    have hx : x^2+1=0 := by
      apply (mul_eq_zero.mp (show x*(x^2+1)=0 from ?_)).resolve_left nx
      rw [z] at e
      linear_combination -e
    linear_combination hx
  have hx : (x-1)*(x+1)=0 := by linear_combination x*z+et
  rcases mul_eq_zero.mp hx with a|a
  · right; right; linear_combination 2*a-z
  · left; linear_combination 2*a-z

end Base

def Total3 (L : List ℕ) (K : Type*) [Field K] : Prop :=
  ∃ T : Option K, Base.occurs T ∧
    match T with
    | none => Cubic.Family K L
    | some s => Cubic.Soluble (s+1) ((s+2)*(L.prod^2:ℕ))
        ((s+3)*(L.prod*2^(L.length%3):ℕ)) ((s+4)*((2^(L.length%3))^2:ℕ))

namespace OtbCubicSmooth
variable {F : Type*} [Field F] [CharZero F]

def slope (i : Fin 4) : F := ↑(i.val+1)

theorem distinct : Function.Injective (slope (F := F)) := by
  intro i j e
  unfold slope at e
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := F) e))

theorem nonbranch (i : Fin 4) : ¬ Base.Branch (-(slope i : F)) := by
  fin_cases i <;> norm_num [slope,Base.Branch]

theorem critical (T : F) (c u : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (nu : ∃ i, u i ≠ 0) (h : ∀ i, 3*(T+slope i)*c i*u i^2 = 0) :
    ¬ Base.Branch T ∧ ∑ i, c i*u i^3 ≠ 0 := by
  obtain ⟨i,hi⟩ := nu
  have onlyOne (j) (hj : u j ≠ 0) : T = -slope j := by
    have v := h j
    simpa [hc j,hj,add_eq_zero_iff_eq_neg] using v
  refine ⟨onlyOne i hi ▸ nonbranch i,?_⟩
  rw [Finset.sum_eq_single i]
  · exact mul_ne_zero (hc i) (pow_ne_zero 3 hi)
  · intro j _ hji
    have hj : u j = 0 := by
      by_contra ne
      exact hji (distinct (neg_injective ((onlyOne j ne).symm.trans (onlyOne i hi))))
    simp [hj]
  · simp

/-- Fibre partials and the base tangent derivative cannot vanish together. -/
theorem smooth (c u : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (nu : ∃ i, u i ≠ 0) :
    (∃ i, 3*c i*u i^2 ≠ 0) ∧
    ∀ a b T : F, b^2=a^3+a → a ≠ 0 → T*a=a^2+10*a+1 →
      (∃ i, 3*(T+slope i)*c i*u i^2 ≠ 0) ∨
      b*(2*a+10-T)*(∑ i, c i*u i^3) ≠ 0 := by
  constructor
  · obtain ⟨i,hi⟩ := nu
    exact ⟨i,by simp [hc,hi]⟩
  intro a b T e n t
  by_cases h : ∃ i, 3*(T+slope i)*c i*u i^2 ≠ 0
  · exact .inl h
  push Not at h
  obtain ⟨nb,nf⟩ := critical T c u hc nu h
  exact .inr (mul_ne_zero (fun v => nb (Base.ramification e n t v)) nf)

theorem coefficients {L : List ℕ} (h : Cubic.Places L) :
    ∀ i, (![1,↑(L.prod^2:ℕ),↑(L.prod*2^(L.length%3):ℕ),↑((2^(L.length%3))^2:ℕ)] :
      Fin 4 → F) i ≠ 0 := by
  have nz : 0 ∉ L := fun hz => (h 0 hz).1.ne_zero rfl
  intro i
  fin_cases i <;> simp [nz]
end OtbCubicSmooth

end OddOrderTranscendentalBrauerAndEnriquesTowers
