import K3TranscendentalBrauerAndZeroCycles.EisenFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3TranscendentalBrauerAndZeroCycles

namespace Eisen
abbrev Four := QuadraticAlgebra (ZMod 2) (-1) (-1)

instance no_root : Fact (∀ r : ZMod 2, r^2 ≠ -1 + -1*r) := ⟨by decide⟩

instance char_four : CharP Four 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by apply QuadraticAlgebra.ext <;> decide)

def reduce : E →+* Four := evalRoot QuadraticAlgebra.omega (by
  apply QuadraticAlgebra.ext <;> decide)

lemma reduce_w : reduce w ≠ 1 := by
  rw [reduce,eval_root]
  intro h
  exact zero_ne_one ((show (1:ZMod 2) = 0 from congrArg QuadraticAlgebra.im h).symm)

lemma reduce_cube (z : Four) (hz : z ≠ 0) : z^3=1 := by
  rcases z with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;>
    first | apply QuadraticAlgebra.ext <;> decide | exact (hz rfl).elim

lemma cast_odd {x : ℤ} (h : ¬(2:ℤ) ∣ x) : (x:Four) = 1 := by
  have e : (2:ℤ) ∣ x-1 := by omega
  obtain ⟨n,hn⟩ := e
  have hc := congrArg (fun i : ℤ => (i:Four)) hn
  have h2 : (2:Four) = 0 := by simpa using (CharP.cast_eq_zero Four 2)
  simpa [h2,sub_eq_zero] using hc

end Eisen
end K3TranscendentalBrauerAndZeroCycles
