module
public import PrescribedAllQGoldbach.Defs
public import PrescribedAllQGoldbach.CoreLemmasLabels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {K : Type} [Field K] [Fintype K]

def mark (n : ℕ) (u : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset (Fin m.toList.length),
    if (∑ i ∈ S, (m.toList.get i : ℝ)) = u*n then signSet Sᶜ else 0

theorem markOrigin (n : ℕ) (m : Multiset ℕ) (h : ∀ j ∈ m, 0 < j) :
    mark n 0 m = (-1:ℝ)^m.card := by
  unfold mark
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · simp [signSet]
  · intro S _ hs
    have ht : 0 < ∑ i ∈ S, (m.toList.get i : ℝ) := by
      apply Finset.sum_pos _ (Finset.nonempty_iff_ne_empty.mpr hs)
      intro i _
      exact_mod_cast h _ (by simpa only [Multiset.mem_toList] using m.toList.get_mem i)
    simp only [zero_mul, ite_eq_right ht.ne']

def degrees (X : Polynomial K) : Multiset ℕ := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree

def rough (y : ℕ) (m : Multiset ℕ) := ∀ j ∈ m, y < j

def model (n y : ℕ) (u : ℝ) : ℝ := by
  classical
  exact ∑ᶠ m : Multiset ℕ, if m.sum = n ∧ rough y m then
    mark n u m * n / (∏ j ∈ m.toFinset, (j:ℝ)^m.count j * (m.count j).factorial)
    else 0

def centred (A : Datum K) (y : ℕ) (u v : ℝ) : ℝ := by
  classical
  exact (∑ᶠ X : Polynomial K,
    let Y := Polynomial.C A.slope.val * X + A.H
    if X.Monic ∧ X.natDegree = A.n ∧ A.Q ∣ X - A.r ∧
        (∀ i : Fin A.a, X.coeff (A.n-1-i.val) = A.top i) ∧ Squarefree (X*Y) ∧
        rough y (degrees X) ∧ rough y (degrees Y) then
      mark A.n u (degrees X) * mark A.n v (degrees Y) else 0) / prediction A -
    model A.n y u * model A.n y v

def grid (n : ℕ) : Finset ℝ :=
  ((Finset.range (n+1)).image (fun i : ℕ => (i:ℝ)/n)).filter (· < 51/100)

def weighted (A : Datum K) (y : ℕ) (c : ℝ) (z : ℝ × ℝ) :=
  kernel c z.1 z.2 * centred A y z.1 z.2

def low (n : ℕ) (t : ℝ) := (grid n).filter (fun u => u < t ∨ (u = t ∧ t = 37/100))

def outside (n : ℕ) (t : ℝ) := grid n \ low n t

def allowance (K : Type) [Field K] : ℝ := by
  classical
  exact if smallChar K then 0 else price

omit [Fintype K] in
theorem allowanceSmall (h : smallChar K) : allowance K = 0 := by
  classical
  simp [allowance,h]

theorem allowanceGap (K : Type) [Field K] : allowance K < 2/5 := by
  unfold allowance price
  split <;> norm_num

end
end PrescribedAllQGoldbach
