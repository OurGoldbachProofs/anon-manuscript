import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbExactIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

open MvPolynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

/-- A single binary equation for the whole projective family. -/
def divisor : MvPolynomial (Fin 2) ℤ := ∏ j, binary D L j

omit [Fact ℓ.Prime] in
theorem divisor_degree : (divisor D L).IsHomogeneous ((ℓ+1)*ℓ) := by
  simpa [Branch,divisor] using IsHomogeneous.prod Finset.univ (binary D L) (fun _ => ℓ)
    (fun j _ => homogeneous D L j)

theorem distinct_left (i : Fin ℓ) : rad D L (some i) ≠ rad D L none := by
  have h : padicValRat D.s (rad D L none) = 0 := by
    rw [rad,Int.cast_natCast,padicValRat.of_nat,left_unit,Nat.cast_zero]
  intro e
  rw [← e,left_val] at h
  have hh := (Fact.out : ℓ.Prime).pos
  omega

theorem injective_rad : Function.Injective (rad D L) := by
  intro j k h
  cases j <;> cases k
  · rfl
  · exact (distinct_left D L _ h.symm).elim
  · exact (distinct_left D L _ h).elim
  · rename_i i j
    have hp := coefficient_pos D L
    have hne : (-(coefficient D L : ℤ))^(ℓ+L.length) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr (by positivity))
    have hgt : 1 < (↑(coefficient D L + 1) : ℤ) := by omega
    have he := mul_left_cancel₀ hne h
    exact congrArg some (Fin.ext ((pow_right_inj₀ (by omega) hgt.ne').mp he))

variable {K : Type*} [Field K] [CharZero K]

omit [Fact ℓ.Prime] [CharZero K] in
theorem branch_zero (u : Fin 2 → K) (j : Branch ℓ) :
    aeval u (binary D L j) = 0 ↔ u 0 ^ ℓ = (rad D L j : K) * u 1 ^ ℓ := by
  simp [binary,sub_eq_zero]

omit [CharZero K] in
theorem divisor_iff :
    Soluble D L K ↔ ∃ u : Fin 2 → K, (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧ aeval u (divisor D L) = 0 := by
  rw [projective]
  constructor
  · rintro ⟨j,x,y,h,hxy⟩
    refine ⟨![x,y],hxy,?_⟩
    rw [divisor,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((branch_zero D L _ j).mpr h)
  · rintro ⟨u,hu,h⟩
    rw [divisor,map_prod,Finset.prod_eq_zero_iff] at h
    obtain ⟨j,_,hj⟩ := h
    exact ⟨j,u 0,u 1,(branch_zero D L u j).mp hj,hu⟩

theorem divisor_smooth (u : Fin 2 → K) (hu : u 0 ≠ 0 ∨ u 1 ≠ 0)
    (h : aeval u (divisor D L) = 0) : aeval u (pderiv 0 (divisor D L)) ≠ 0 := by
  rw [divisor,map_prod,Finset.prod_eq_zero_iff] at h
  obtain ⟨j,hj,hx⟩ := h
  have hh := (branch_zero D L u j).mp hx
  have hy : u 1 ≠ 0 := by
    intro h0
    rw [h0,zero_pow (Fact.out : ℓ.Prime).ne_zero,mul_zero] at hh
    exact hu.elim (fun h1 => h1 (eq_zero_of_pow_eq_zero hh)) (fun h1 => h1 h0)
  rw [divisor,← Finset.mul_prod_erase _ _ hj,pderiv_mul,map_add,map_mul,map_mul,hx,
    zero_mul,add_zero,map_prod]
  apply mul_ne_zero (jacobian D L j u hx hu)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi he
  have h' := mul_right_cancel₀ (pow_ne_zero ℓ hy) (((branch_zero D L u i).mp he).symm.trans hh)
  exact (Finset.mem_erase.mp hi).1 (injective_rad D L (Int.cast_injective h'))

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
