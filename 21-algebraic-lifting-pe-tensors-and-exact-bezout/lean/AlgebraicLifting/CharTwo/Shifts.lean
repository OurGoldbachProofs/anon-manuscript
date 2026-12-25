import AlgebraicLifting.CharTwo.Phase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2] [Fintype K]
namespace Model
variable (A : Model ι K)

theorem shiftSum (B : Finset ι) (f : Vec ι K →+ K) (t : ι → K) (v : ι → K)
    (hv : ∀ i ∈ B, A.W i ⬝ᵥ v = 0) (a b : K) :
    A.total B f t = χ (t ⬝ᵥ A.Q (a • v,b • v) + f (a • v,b • v)) *
      ∑ z : Vec ι K, A.mask B z * χ (t ⬝ᵥ A.Q z + f z) *
        χ (a * (v ⬝ᵥ A.H t *ᵥ z.2) + b * (v ⬝ᵥ A.H t *ᵥ z.1)) := by
  rw [total, ← Equiv.sum_comp (Equiv.addRight (a • v,b • v)), mul_sum]
  apply sum_congr rfl
  intro z _
  have hm : A.mask B (z + (a • v,b • v)) = A.mask B z := by
    have he (i : ι) (hi : i ∈ B) : A.u i (a • v,b • v) = 0 := by
      ext l
      fin_cases l <;> simp [u,dotProduct_smul,hv i hi]
    simp only [mask, uAdd]
    congr 1
    exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [he i hi, add_zero])
  simp only [Equiv.coe_addRight, hm,changePhase,map_add,χ_add]
  ring

theorem vanish (B : Finset ι) (f : Vec ι K →+ K) (s : ι → K)
    {j : ι} (hj : j ∈ B) (d : K) (hd : d ≠ 0)
    (h : ∀ a b : K, A.total B f s =
      ∑ z : Vec ι K, A.mask B z * χ (s ⬝ᵥ A.Q z + f z) *
        χ (a * (d * (A.W j ⬝ᵥ z.2)) + b * (d * (A.W j ⬝ᵥ z.1)))) :
    A.total B f s = 0 := by
  have he (w : V K) : A.total B f s = ∑ z, A.mask B z * χ (s ⬝ᵥ A.Q z + f z) *
      χ (w ⬝ᵥ A.u j z) := by
    simpa [dotProduct,Fin.sum_univ_two,u,← mul_assoc,hd,add_comm] using h (w 1/d) (w 0/d)
  have hh := sum_congr (s₁ := univ) rfl (fun w _ => he w)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  have hz (z : Vec ι K) :
      ∑ w, A.mask B z * χ (s ⬝ᵥ A.Q z + f z) * χ (w ⬝ᵥ A.u j z) = 0 := by
    rw [← mul_sum, orth]
    split
    · next hn =>
      have hm : A.mask B z = 0 := ite_eq_right (fun hf => hf j hj hn)
      rw [hm,zero_mul,zero_mul]
    · rw [mul_zero]
  simp_rw [hz,sum_const_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem distinguish (B : Finset ι) (low : ∀ i ∈ B, A.e i = 0)
    (f : Vec ι K →+ K) (t s : ι → K) (ht : A.total B f t ≠ 0) (hs : A.total B f s ≠ 0)
    (he : ∀ i ∉ B, t i = s i) (j : ι) (hj : j ∈ B) (v : ι → K)
    (hv : ∀ i ∈ B, A.W i ⬝ᵥ v = 0) (hi : ∀ i ∈ B, v i = if i = j then 1 else 0)
    (hz : ∀ x, v ⬝ᵥ A.H t *ᵥ x = 0) : t j = s j := by
  have hd (x : ι → K) : v ⬝ᵥ A.H s *ᵥ x = (s j - t j) * (A.W j ⬝ᵥ x) := by
    have hf (p : ι → K) : v ⬝ᵥ A.H p *ᵥ x =
        ∑ i, (v i * (p i * (A.W i ⬝ᵥ x)) + x i * (p i * (A.W i ⬝ᵥ v)) +
          v i * (A.e i * p i * x i)) := by
      rw [H,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,dotProduct_transpose_mulVec,
        ← mulVec_mulVec,← mulVec_mulVec]
      simp only [dotProduct, mulVec_diagonal, ← sum_add_distrib]
      rfl
    conv_lhs => rw [← sub_zero (v ⬝ᵥ _), ← hz x, hf, hf, ← sum_sub_distrib]
    rw [sum_eq_single j]
    · simp [hi j hj,hv j hj,low j hj,sub_mul]
    · intro i _ hn
      by_cases h : i ∈ B
      · simp [hi i h, hn, hv i h]
      · rw [he i h,sub_self]
    · simp
  by_contra hne
  apply hs
  apply A.vanish B f s hj (s j-t j) (sub_ne_zero.mpr (Ne.symm hne))
  intro a b
  have heq : s ⬝ᵥ A.Q (a • v,b • v) = t ⬝ᵥ A.Q (a • v,b • v) := by
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ B
    · have hu : A.u i (a • v,b • v) = 0 := by
        ext l
        fin_cases l <;> simp [u,dotProduct_smul,hv i h]
      rw [A.lowZero i (low i h) _ hu,mul_zero,mul_zero]
    · rw [he i h]
  have h0 := A.shiftSum B f t v hv a b
  simp only [hz, mul_zero,zero_add,χ_zero,mul_one] at h0
  have h1 : χ (t ⬝ᵥ A.Q (a • v,b • v) + f (a • v,b • v)) = 1 :=
    mul_right_cancel₀ ht (h0.symm.trans (one_mul _).symm)
  simpa only [heq,h1,one_mul,hd] using A.shiftSum B f s v hv a b

end Model
end AlgebraicLifting.CharTwo.Directed
