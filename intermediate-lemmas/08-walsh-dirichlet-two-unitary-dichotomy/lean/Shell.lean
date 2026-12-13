import Rank

noncomputable section
namespace WD
open scoped ComplexConjugate Matrix
set_option autoImplicit false
variable {p e : ℕ}

def U (p e : ℕ) : Matrix (I (p+e) × I p) (I (p+e) × I p) ℂ :=
  Matrix.of fun x y => tensor x.1 x.2 y.1 y.2

def pairW (i j : J p e) := w j.1 i.1 * w j.2 i.2

lemma pairOrt (i j : J p e) :
    ∑ x, conj (pairW i x) * pairW j x = if i = j then (N (p+e) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pairW, map_mul, wc]
  simp_rw [mul_mul_mul_comm (w _ i.1) _ (w _ j.1), ← Finset.mul_sum, wort,
    ← Finset.sum_mul, wort]
  simp [Prod.ext_iff, N, pow_add, mul_comm]
  split_ifs <;> simp_all

lemma rowsHigh (h k : I (p+e)) :
    ∑ i : J p e, conj (high p (p+e) (idx i) h) * high p (p+e) (idx i) k =
      if h = k then (N (p+e) : ℂ) else 0 := by
  let M : Matrix (I (p+e)) (I (p+e)) ℂ :=
    Matrix.of fun x y => high p (p+e) (idx (split p e y)) x
  have hn : (N (p+e) : ℂ) ≠ 0 := by simp [N]
  have hh : Mᴴ * M = (N (p+e) : ℂ) • (1 : Matrix _ _ ℂ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
      Complex.star_def, highOrt, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp [mul_ite]
  have hi : ((N (p+e) : ℂ)⁻¹ • Mᴴ) * M = 1 := by
    rw [Matrix.smul_mul, hh, inv_smul_smul₀ hn]
  have hr := congrArg ((N (p+e) : ℂ) • ·) (mul_eq_one_comm.mp hi)
  rw [Matrix.mul_smul, smul_inv_smul₀ hn] at hr
  have hv := congrArg (fun X => X k h) hr
  rw [← Equiv.sum_comp (split p e)]
  simpa [Matrix.mul_apply, M, Matrix.one_apply, mul_comm, eq_comm] using hv

def amp (j : J p e) (r m : I p) (h : I (p+e)) :=
  base p (p+e) (idx j) m * high p (p+e) (idx j) h * ft p (p+e) (idx j) m r

lemma ampGram (j : J p e) (h k : I (p+e)) (m l : I p) :
    ∑ r, conj (amp j r m h) * amp j r l k =
    if m = l then conj (high p (p+e) (idx j) h) * high p (p+e) (idx j) k *
      (N p : ℂ)^2 else 0 := by
  unfold amp
  simp only [map_mul]
  simp_rw [mul_mul_mul_comm (conj _ * _) _ (_ * high _ _ _ _), ← Finset.mul_sum, ftGram]
  split
  next he =>
    subst l
    rw [mul_mul_mul_comm, base, normPhase (root _ _) (by unfold N; positivity), one_mul]
  next => simp

def reorder (p e : ℕ) : I p × J p e ≃ I (p+e) × I p :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))).trans
      (Equiv.prodCongr (split p e).symm (Equiv.refl _))

lemma entry (x : I p × J p e) (h : I (p+e)) (m : I p) :
    U p e (reorder p e x) (h,m) =
    (∑ j, amp j x.1 m h * pairW j x.2) / scale p e := by
  change tensor ((split p e).symm (x.2.1,x.1)) x.2.2 h m = _
  unfold tensor coeff left amp pairW
  simp only [Equiv.apply_symm_apply]
  apply congrArg (fun z : ℂ => z / scale p e)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unitary (p e : ℕ) : (U p e)ᴴ * U p e = 1 := by
  ext ⟨h,m⟩ ⟨k,l⟩
  rw [Matrix.mul_apply, ← Equiv.sum_comp (reorder p e), Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, entry, Complex.star_def, map_div₀, div_mul_div_comm,
    ← Finset.sum_div]
  simp_rw [contract pairW _ pairOrt, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [ampGram, Finset.sum_ite_irrel, ← Finset.sum_mul, rowsHigh]
  simp only [Prod.mk.injEq, scale, map_mul, map_natCast, Finset.sum_const_zero]
  split_ifs <;> simp_all [N]
  field_simp

def bits (k : ℕ) := (k-3)/2
def extra (k : ℕ) := (k-3)%2

theorem dichotomy (k : ℕ) (hk : 7 ≤ k) :
    let p := bits k
    let e := extra k
    p+e = (k-2)/2 ∧ N p * N (p+e) = N (k-3) ∧
    V2 p e = A p e * B p e ∧ (V2 p e).rank = N (p+e) ∧
    (V1 p e)ᴴ * V1 p e = (N e : ℂ) • (1 : Matrix _ _ ℂ) ∧
    (normalized p e)ᴴ * normalized p e = 1 := by
  unfold bits extra
  dsimp only
  refine ⟨by lia, ?_, factor _ _, exactRank (by lia) (by lia), gram _ _, normalized_isometry _ _⟩
  unfold N
  rw [← pow_add, show (k-3)/2 + ((k-3)/2 + (k-3)%2) = k-3 by lia]

theorem odd_cut (k : ℕ) (hk : Odd k) : extra k = 0 := by
  unfold extra
  rw [Nat.odd_iff] at hk
  lia

theorem even_obstruction (p : ℕ) : (V1 p 1)ᴴ * V1 p 1 ≠ 1 := by
  rw [gram]
  intro h
  have hh := congrArg (fun X => X (0,0) (0,0)) h
  norm_num [N] at hh

end WD
