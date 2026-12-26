import GraphMatroidZenithCore.LatinBoard

/-! Vertex weights for a simultaneous affine change of all edge factors. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

def latinBin (n j : ℕ) (a c : ℤ) : ℤ := a^j * c^(n-j) * n.choose j

theorem latinBin_zero {n j : ℕ} (h : n < j) (a c : ℤ) : latinBin n j a c = 0 := by
  simp [latinBin,Nat.choose_eq_zero_of_lt h]

theorem latinBin_identity (n j : ℕ) : latinBin n j 1 0 = if n = j then 1 else 0 := by
  rcases lt_trichotomy n j with h|h|h
  · simp [latinBin_zero h,h.ne]
  · simp [latinBin,h]
  · simp [latinBin,h.ne',zero_pow (Nat.sub_pos_of_lt h).ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinIndexOf (f : ι → ℕ) : ι →₀ ℕ := ∑ i, Finsupp.single i (f i)

theorem latinIndexOf_inj {f g : ι → ℕ} (h : latinIndexOf f = latinIndexOf g) : f = g := by
  funext i
  have hh := DFunLike.congr_fun h i
  simpa [latinIndexOf,Finsupp.finsetSum_apply,Finsupp.single_apply] using hh

theorem latinAffine (n j : ι → ℕ) (a c : ι → ℤ) :
    (∏ i, (C (a i) * X i + C (c i)) ^ n i).coeff (latinIndexOf j) =
      ∏ i, latinBin (n i) (j i) (a i) (c i) := by
  let w := fun i k => latinBin (n i) k (a i) (c i)
  let f := fun i k => C (w i k) * (X i : MvPolynomial ι ℤ)^k
  have h (i : ι) : (C (a i) * X i + C (c i)) ^ n i = ∑ k ∈ range (n i + 1), f i k := by
    rw [add_pow]
    apply sum_congr rfl
    intro k _
    simp only [f,w,latinBin,map_mul,map_pow,map_natCast,mul_pow]
    ring
  simp_rw [h]
  rw [prod_univ_sum, coeff_sum, sum_eq_single j]
  · unfold f
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul]
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_one]
    simp [latinIndexOf,coeff_monomial,w]
  · intro k _ hk
    unfold f
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul]
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_one]
    have hne : latinIndexOf k ≠ latinIndexOf j := fun he => hk (latinIndexOf_inj he)
    unfold latinIndexOf at hne ⊢
    rw [coeff_monomial, ite_eq_right hne, mul_zero]
  · intro hj
    rw [Fintype.mem_piFinset] at hj
    push Not at hj
    obtain ⟨i,hi⟩ := hj
    rw [mem_range] at hi
    rw [prod_eq_zero (mem_univ i)]
    · simp
    · simp [f,w,latinBin_zero (show n i < j i by omega)]

def latinCol (D : LatinBoard ι) (j : ι) : ℕ := ∑ i, D (i,j)

def latinHere (k : ℕ) (i a : ι) := if i = a then k else k-1

def latinRx (s : ℤ) (i : ι) : MvPolynomial (ι ⊕ ι) ℤ := X (Sum.inl i) + C s

def latinRy (s : ℤ) (b j : ι) : MvPolynomial (ι ⊕ ι) ℤ :=
  (if j = b then 1 else X (Sum.inr j)) - C s

def latinTarget (p : ℕ) (a b d : ι) : (ι ⊕ ι) →₀ ℕ :=
  latinIndexOf (Sum.elim (fun i => latinHere p i a) (fun j =>
    if j = b then 0 else latinHere p j d))

def latinEdgeProd (s : ℤ) (b : ι) (U V : LatinBoard ι) : MvPolynomial (ι ⊕ ι) ℤ :=
  (∏ i, latinRx s i ^ latinDeg U i) * (∏ j, latinRy s b j ^ latinCol V j)

def latinRowBin (s : ℤ) (p : ℕ) (a i : ι) (n : ℕ) : ℤ :=
  latinBin n (latinHere p i a) 1 s

def latinColBin (s : ℤ) (p : ℕ) (b d j : ι) (n : ℕ) : ℤ :=
  if j = b then (1-s)^n else latinBin n (latinHere p j d) 1 (-s)

theorem latinEdgeCoeff (s : ℤ) (p : ℕ) (a b d : ι) (U V : LatinBoard ι) :
    (latinEdgeProd s b U V).coeff (latinTarget p a b d) =
    (∏ i, latinRowBin s p a i (latinDeg U i)) * ∏ j, latinColBin s p b d j (latinCol V j) := by
  let n := Sum.elim (latinDeg U) (latinCol V)
  let h := Sum.elim (fun _ : ι => (1 : ℤ)) (fun j => if j = b then 0 else 1)
  let c := Sum.elim (fun _ : ι => s) (fun j => if j = b then 1-s else -s)
  let e := Sum.elim (fun i => latinHere p i a) (fun j => if j = b then 0 else latinHere p j d)
  have he := latinAffine n e h c
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at he
  have hg (j : ι) : C (h (Sum.inr j)) * (X (Sum.inr j) : MvPolynomial (ι ⊕ ι) ℤ) +
      C (c (Sum.inr j)) = latinRy s b j := by
    by_cases hj : j = b <;> simp [h,c,hj,latinRy,sub_eq_add_neg]
  have ht (j : ι) : latinBin (n (Sum.inr j)) (e (Sum.inr j)) (h (Sum.inr j)) (c (Sum.inr j)) =
      latinColBin s p b d j (latinCol V j) := by
    by_cases hj : j = b <;> simp [n,e,h,c,hj,latinColBin,latinBin]
  simp_rw [hg,ht] at he
  simpa only [n,e,h,c,Sum.elim_inl,Sum.elim_inr,map_one,one_mul] using! he

end GraphMatroidZenith
