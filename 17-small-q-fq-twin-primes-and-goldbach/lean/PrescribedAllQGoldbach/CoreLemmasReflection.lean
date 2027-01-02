module
public import PrescribedAllQGoldbach.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

def conv (a b : ℕ → ℚ) (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (s+1), a i * b (s-i)

theorem coeffConv (a b : ℕ → ℚ) (s : ℕ) :
    PowerSeries.coeff s (PowerSeries.mk a * PowerSeries.mk b) = conv a b s := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) s

theorem convAssoc (a b c : ℕ → ℚ) (s : ℕ) :
    conv a (conv b c) s = conv (conv a b) c s := by
  have e (f g : ℕ → ℚ) : PowerSeries.mk (conv f g) =
      PowerSeries.mk f * PowerSeries.mk g := by
    ext i
    rw [PowerSeries.coeff_mk, coeffConv]
  rw [← coeffConv, ← coeffConv, e, e, mul_assoc]

/-- d (i+1) stores divisor degree i. Both weights already contain q⁻ⁱ. -/
theorem complementaryDivisorReflection (L B : ℕ) (h : L ≤ B)
    (d a b : ℕ → ℚ) 
    (hs : ∀ i ≤ B, d (B+1-i) = d (L+i))
    (hi : ∀ s < L+B, conv b a s = if s = 0 then 1 else 0) :
    let C := conv a (fun j => d (j+1) - d j)
    ∑ s ∈ Finset.Ico L (B+1), C s =
      ∑ i ∈ Finset.Ico 1 (B+1), a i *
        ∑ l ∈ Finset.Ico (L-i) (L+i), conv b C l := by
  intro C
  have inv (l : ℕ) (hl : l < L+B) : conv b C l = d (l+1) - d l := by
    unfold C
    rw [convAssoc, conv, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [hi 0 (by omega)]
    · intro i im ine
      simp [hi i (by have := Finset.mem_range.mp im; omega), ine]
  have pad (s : ℕ) (hs' : s ≤ B) :
      C s = ∑ i ∈ Finset.range (B+1), a i * (d (s+1-i) - d (s-i)) := by
    calc
      _ = ∑ i ∈ Finset.range (s+1), a i * (d (s+1-i) - d (s-i)) := by
        apply Finset.sum_congr rfl
        intro i im
        have := Finset.mem_range.mp im
        rw [show s+1-i = s-i+1 by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ ine
        simp only [Finset.mem_range] at ine
        simp [show s+1-i = 0 by omega, show s-i = 0 by omega]
  rw [Finset.sum_congr rfl (fun s sm => pad s (by have := Finset.mem_Ico.mp sm; omega)),
    Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have tel (i : ℕ) : ∑ s ∈ Finset.Ico L (B+1), (d (s+1-i) - d (s-i)) =
      d (B+1-i) - d (L-i) :=
    Finset.sum_Ico_sub (fun t => d (t-i)) (by omega : L ≤ B+1)
  simp_rw [tel]
  symm
  calc
    _ = ∑ i ∈ Finset.Ico 1 (B+1), a i * (d (B+1-i) - d (L-i)) := by
      apply Finset.sum_congr rfl
      intro i im
      have := Finset.mem_Ico.mp im
      rw [hs i (by omega), Finset.sum_congr rfl
        (fun l lm => inv l (by have := Finset.mem_Ico.mp lm; omega)),
        Finset.sum_Ico_sub d (by omega : L-i ≤ L+i)]
    _ = _ := by
      apply Finset.sum_subset (by intro i im; simp at im ⊢; omega)
      intro i im ine
      simp at im ine
      have : i = 0 := by omega
      subst i
      rw [hs 0 (by omega)]
      simp

def weight (q : ℚ) (a : ℕ → ℚ) (i : ℕ) := (q⁻¹)^i * a i

theorem weightedInverse (q : ℚ) (a b : ℕ → ℚ) (s : ℕ)
    (h : conv a b s = if s = 0 then 1 else 0) :
    conv (weight q b) (weight q a) s = if s = 0 then 1 else 0 := by
  have hc : conv b a s = conv a b s := by rw [← coeffConv, ← coeffConv, mul_comm]
  calc
    _ = (q⁻¹)^s * conv b a s := by
      rw [conv,conv,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have he : i+(s-i) = s := by have := Finset.mem_range.mp hi; omega
      unfold weight
      rw [show (q⁻¹)^s = (q⁻¹)^i * (q⁻¹)^(s-i) by rw [← pow_add,he]]
      ring
    _ = _ := by rw [hc,h]; split <;> simp_all

end
end PrescribedAllQGoldbach
