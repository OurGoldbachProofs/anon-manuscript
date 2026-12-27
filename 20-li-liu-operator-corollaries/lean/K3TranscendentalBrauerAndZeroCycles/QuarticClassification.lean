import K3TranscendentalBrauerAndZeroCycles.K3ZeroCycleInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Quartic

def RationalPoint (a : Coeff) : Prop := ∃ x : Fin 4 → ℚ, x ≠ 0 ∧ diagonal a x = 0

theorem equivalent_point {a b : Coeff} (eq : Equivalent a b) (p : RationalPoint b) :
    RationalPoint a := by
  obtain ⟨σ,u,c,h⟩ := eq
  obtain ⟨y,hy,he⟩ := p
  let x : Fin 4 → ℚ := fun j => y (σ.symm j) / (u (σ.symm j)).val
  have hx (i : Fin 4) : x (σ i) = y i / (u i).val := by simp [x]
  refine ⟨x,?_,?_⟩
  · intro hz
    apply hy
    ext i
    have hi := hx i
    rw [hz] at hi
    simpa using hi.symm
  · unfold diagonal at he ⊢
    rw [← Equiv.sum_comp σ]
    calc
      _ = c.val * ∑ i, algebraMap ℚ ℚ (b i) * y i ^ 4 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [h,hx]
        change c.val * b i * (u i).val ^ 4 * (y i / (u i).val)^4 = c.val * (b i*y i^4)
        have hne := (u i).ne_zero
        field_simp
      _ = 0 := by rw [he,mul_zero]

theorem cancelling_pair (a b c : ℚ) : RationalPoint ![a,b,c,-c] := by
  refine ⟨![0,0,1,1],fun h => ?_,?_⟩
  · have hx := congrFun h 2
    simp at hx
  · simp [diagonal, Fin.sum_univ_four]

theorem exceptional_point {a : Coeff} (h : Exceptional a) : RationalPoint a := by
  rcases h with h | h
  · exact equivalent_point h (cancelling_pair 1 1 2)
  · exact equivalent_point h (cancelling_pair 1 1 8)

theorem caught_example :
    ∃ x y z w : ℚ, x^4+2*y^4 = z^4+4*w^4 ∧ x ≠ 0 :=
  ⟨1,0,1,0,by norm_num,one_ne_zero⟩

open MvPolynomial

def quarticForm (a : Coeff) : MvPolynomial (Fin 4) ℚ :=
  ∑ i, C (a i) * X i ^ 4

theorem smooth {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] {a : Coeff} (h : ∀ i, a i ≠ 0)
    (x : Fin 4 → K) (hx : x ≠ 0) : ∃ i, aeval x (pderiv i (quarticForm a)) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have he : pderiv i (quarticForm a) = C (a i) * (4 * X i ^ 3) := by
    unfold quarticForm
    rw [map_sum,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  have h4 : (4 : K) ≠ 0 := by
    norm_num
  exact ⟨i, by simp [he,hi,h4,h i]⟩

theorem two_in_eight : ∀ x : ZMod 8, 2 • x = 0 → ∃ y : ZMod 8, x = 2 • y := by
  decide +kernel

theorem odd_coset_order :
    ∀ x : ZMod 8, (¬∃ y : ZMod 8, x = 2 • y) →
      8 • x = 0 ∧ 4 • x ≠ 0 ∧ 2 • x ≠ 0 := by decide +kernel

variable {B : Type*} [AddCommGroup B] {A : AddSubgroup B} {a : Coeff}

theorem quaternion_image (h : Comparison a A) (x : B) (hx : 2 • x = 0) : x ∈ A := by
  by_cases ha : Exceptional a
  · obtain ⟨e,he⟩ := h.2 ha
    apply (he x).mpr
    exact two_in_eight _ (by rw [← map_nsmul,hx,map_zero])
  · rw [h.1 ha]
    exact AddSubgroup.mem_top _

theorem transcendental_image (h : Comparison a A) (x : B) (hx : x ∉ A) :
    RationalPoint a ∧ 8 • x = 0 ∧ 4 • x ≠ 0 ∧ 2 • x ≠ 0 := by
  have ha : Exceptional a := by
    by_contra hn
    exact hx (by rw [h.1 hn]; exact AddSubgroup.mem_top _)
  obtain ⟨e,he⟩ := h.2 ha
  obtain ⟨h₈,h₄,h₂⟩ := odd_coset_order (e x) (mt (he x).mpr hx)
  refine ⟨exceptional_point ha,e.injective ?_,fun h => h₄ ?_,fun h => h₂ ?_⟩
  · rw [map_nsmul,h₈,map_zero]
  · rw [← map_nsmul,h,map_zero]
  · rw [← map_nsmul,h,map_zero]

theorem no_odd_instance (h : Comparison a A) :
    ¬ (¬ RationalPoint a ∧ ∃ x : B, x ∉ A) := by
  rintro ⟨hp,x,hx⟩
  exact hp (transcendental_image h x hx).1

end Quartic
end K3TranscendentalBrauerAndZeroCycles
end
