import PoissonMaster.GaussianPairing
import PoissonMaster.Barriers

/-! Gaussian quadrature for the matrix used in the scalar-moment obstruction.
The coefficient at level i is exact while k+i < 2n. This stronger invariant
makes the missing transition to level n vanish in the only case where needed. -/
namespace PoissonMaster
namespace Gaussian
open Polynomial MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 800000

def coefficient (μ σ : ℝ) (k i : ℕ) :=
  avg ((C μ + C σ * X)^k * pol i)

theorem coefficient_start (μ σ : ℝ) (i : ℕ) :
    coefficient μ σ 0 i = if i = 0 then 1 else 0 := by
  simpa [coefficient, pol_zero, eq_comm] using pairing_pol 0 i

theorem raise (i : ℕ) : X * pol i = pol (i+1) + C (i:ℝ) * pol (i-1) := by
  rw [pol_next]
  cases i with
  | zero => simp [pol_zero]
  | succ i => rw [lowering,Nat.cast_succ,Nat.add_sub_cancel,sub_add_cancel]

theorem coefficient_step (μ σ : ℝ) (k i : ℕ) :
    coefficient μ σ (k+1) i =
      μ * coefficient μ σ k i + σ * coefficient μ σ k (i+1) +
      σ*i*coefficient μ σ k (i-1) := by
  let p : ℝ[X] := (C μ+C σ*X)^k
  have id : (C μ+C σ*X)^(k+1)*pol i = C μ*(p*pol i) + C σ*(p*pol (i+1)) +
      C σ*(C (i:ℝ)*(p*pol (i-1))) := by
    rw [pow_succ, mul_assoc,add_mul,mul_assoc,raise]
    unfold p
    ring
  unfold coefficient
  rw [id,avg_add,avg_add,avg_scale,avg_scale,avg_scale,avg_scale,mul_assoc σ (i:ℝ)]

theorem coefficient_outside (μ σ : ℝ) {k i : ℕ} (hk : k < i) :
    coefficient μ σ k i = 0 := by
  induction k generalizing i with
  | zero => simp [coefficient_start, Nat.ne_of_gt hk]
  | succ k ih =>
    rw [coefficient_step, ih (by omega), ih (by omega), ih (by omega)]
    ring

def rootFact (j : ℕ) := Real.sqrt (j.factorial : ℝ)

theorem rootFact_next (j : ℕ) :
    rootFact (j+1) = Real.sqrt ((j+1:ℕ):ℝ) * rootFact j := by
  unfold rootFact
  rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (by positivity)]

theorem weighted_entry {n : ℕ} (μ σ : ℝ) (i j : Fin n) :
    hermite n μ σ j i * rootFact i =
      (if j=i then μ * rootFact j else 0) +
      (if j.val=i.val+1 then σ * rootFact j else 0) +
      (if j.val=i.val-1 then σ*i.val*rootFact j else 0) := by
  by_cases e : j = i
  · subst j
    by_cases h : i.val=0
    · simp [hermite,h]
    simp [hermite,show i.val ≠ i.val-1 by omega]
  by_cases h : j.val=i.val+1
  · simp only [hermite,e,h,or_true,↓reduceIte,zero_add,
      show i.val+1 ≠ i.val-1 by omega,add_zero,max_eq_left (by omega : i.val ≤ i.val+1),
      rootFact_next,mul_assoc]
  by_cases g : j.val+1=i.val
  · have ms : j.val=i.val-1 := by omega
    simp only [hermite,ite_eq_right e, ite_eq_left (Or.inl g : j.val+1=i.val ∨ i.val+1=j.val),
      ite_eq_right h, ite_eq_left ms,zero_add,max_eq_right (by omega : j.val ≤ i.val)]
    rw [← g,rootFact_next,← mul_assoc,mul_assoc σ,← sq, Real.sq_sqrt (by positivity)]
  by_cases z : i.val = 0
  · have ne : j.val ≠ 1 := by omega
    simp [hermite, e, z, ne, Ne.symm ne]
  have hn : j.val ≠ i.val-1 := by omega
  have hh : i.val+1 ≠ j.val := Ne.symm h
  simp [hermite, e, h, hh, g, hn]

theorem select {n : ℕ} (f : Fin n → ℝ) (k : ℕ) :
    (∑ j, if j.val=k then f j else 0) = if h : k<n then f ⟨k,h⟩ else 0 := by
  by_cases h : k<n
  · simp only [dite_eq_left h]
    rw [sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun eq => hj (Fin.ext eq))
    · simp
  · rw [dite_eq_right h]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem weighted_step {n : ℕ} (μ σ : ℝ) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, f j * hermite n μ σ j i) * rootFact i =
      μ * (f i * rootFact i) +
      σ * (if h : i.val+1<n then f ⟨i.val+1,h⟩ * rootFact (i.val+1) else 0) +
      σ*i.val*(f ⟨i.val-1, by omega⟩ * rootFact (i.val-1)) := by
  rw [sum_mul]
  simp only [mul_assoc, weighted_entry, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [sum_ite_eq' _ i, select, select, dite_eq_left (by omega : i.val-1<n)]
  simp only [mem_univ,↓reduceIte]
  split <;> ring

theorem weighted_power {n : ℕ} (o : Fin n) (ho : o.val=0) (μ σ : ℝ)
    (k : ℕ) (i : Fin n) (hk : k+i.val < 2*n) :
    (hermite n μ σ ^ k) o i * rootFact i = coefficient μ σ k i := by
  induction k generalizing i with
  | zero =>
    rw [coefficient_start,pow_zero,Matrix.one_apply]
    by_cases h : o = i
    · subst i
      simp [rootFact, ho]
    simp [h, show i.val ≠ 0 from fun h0 => h (Fin.ext (ho.trans h0.symm))]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply,weighted_step,coefficient_step,ih i (by omega)]
    have hl := ih (⟨i.val-1,by omega⟩ : Fin n) (by simp only; omega)
    simp only at hl
    rw [hl]
    by_cases h : i.val+1 < n
    · rw [dite_eq_left h]
      have hr := ih (⟨i.val+1,h⟩ : Fin n) (by simp only; omega)
      rw [show (hermite n μ σ ^ k) o ⟨i.val+1,h⟩ * rootFact (i.val+1) =
        coefficient μ σ k (i.val+1) from hr]
    · rw [dite_eq_right h, coefficient_outside μ σ (by omega : k < i.val+1)]

theorem jacobi_moment {n : ℕ} (o : Fin n) (ho : o.val = 0) (μ σ : ℝ)
    (k : ℕ) (hk : k ≤ 2*n-1) :
    (hermite n μ σ ^ k) o o = ∫ x, (μ + σ*x)^k ∂standard := by
  simpa [ho,rootFact,coefficient,avg,pol_zero] using weighted_power o ho μ σ k o (by omega)

/-- The spectral lower bound and the first 2n moments refer to exactly the same matrix. -/
theorem jacobi_obstruction (n : ℕ) (hn : 0 < n) (μ σ R : ℝ) (hs : 0 ≤ σ)
    (hR : R < μ - 2 * Real.sqrt (n-1 : ℕ) * σ) :
    (∀ k : ℕ, k ≤ 2*n-1 → (hermite n μ σ ^ k) ⟨0,hn⟩ ⟨0,hn⟩ =
      ∫ x, (μ + σ*x)^k ∂standard) ∧
    ∀ eig : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (hermite n μ σ)) eig → R < eig :=
  ⟨jacobi_moment ⟨0,hn⟩ rfl μ σ, fun e h => hR.trans_le (hermiteFloor n μ σ e hs h)⟩

end
end Gaussian
end PoissonMaster
