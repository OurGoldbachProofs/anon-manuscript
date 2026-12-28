import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {R : Type*} [CommSemiring R]

theorem convolutionPrime (f g : ArithmeticFunction R)
    (hf : f 1 = 1) (hg : g 1 = 1) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f p + g p := by
  have h : p.divisorsAntidiagonal = {(1,p),(p,1)} := by
    ext ⟨a,b⟩
    rw [Nat.mem_divisorsAntidiagonal]
    simp only [hp.ne_zero,ne_eq,not_false_eq_true,and_true,Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro e
      rcases (Nat.dvd_prime hp).1 (show a ∣ p from ⟨b,e.symm⟩) with rfl|rfl
      · exact Or.inl ⟨rfl, by simpa using e⟩
      · exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos (e.trans (mul_one _).symm)⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  rw [ArithmeticFunction.mul_apply, h]
  simp [hf,hg, hp.ne_one, hp.ne_one.symm, add_comm]

theorem multiplicativeProduct {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) {n m : ℕ} (h : n.Coprime m) :
    (f*g) (n*m) = (f*g) n * (f*g) m :=
  (hf.mul hg).map_mul_of_coprime h

end MalleConjectureAndStackyTamagawaSystems
