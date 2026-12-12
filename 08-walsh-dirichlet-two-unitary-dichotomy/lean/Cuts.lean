import Characters

noncomputable section
namespace WD
open scoped ComplexConjugate Matrix
set_option autoImplicit false
variable {p e : ℕ}

lemma contract {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (f : X → Y → ℂ) (d : ℂ)
    (hf : ∀ i j, ∑ t, conj (f i t) * f j t = if i = j then d else 0)
    (a b : X → ℂ) :
    ∑ t, conj (∑ i, a i * f i t) * (∑ j, b j * f j t) =
      d * ∑ i, conj (a i) * b i := by
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [mul_mul_mul_comm (conj (a i)) _ (b _), ← Finset.mul_sum, hf]
  simp [mul_comm]

def ft (p q i m : ℕ) (r : I p) :=
  ∑ y : I p, wave p q i m y * w r y

lemma ftGram (q i : ℕ) (m l : I p) :
    ∑ r : I p, conj (ft p q i m r) * ft p q i l r =
    if m = l then (N p : ℂ)^2 else 0 := by
  unfold ft
  rw [contract (fun y r => w r y) (N p) (by simp only [wc, wort, implies_true]),
    waveOrt, Nat.mod_eq_of_lt m.isLt, Nat.mod_eq_of_lt l.isLt]
  simp [Fin.val_inj, mul_ite, sq]

def split (p e : ℕ) : I (p+e) ≃ J p e :=
  (finCongr (show N (p+e) = N p * N e from pow_add _ _ _)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

def left (j : J p e) (r : I (p+e)) (m : I p) :=
  w (split p e r).1 j.1 * base p (p+e) (idx j) m *
    ft p (p+e) (idx j) m (split p e r).2

def coeff (j : J p e) (r : I (p+e)) (s m : I p) :=
  left j r m * w s j.2

def scale (p e : ℕ) : ℂ := (N p : ℂ) * N (p+e)

def tensor (r : I (p+e)) (s : I p) (h : I (p+e)) (m : I p) : ℂ :=
  (∑ j : J p e, coeff j r s m * high p (p+e) (idx j) h) / scale p e

/-- Representatives 1+4x, with the top bit fixed to zero. -/
theorem shell (r : I (p+e)) (s : I p) (h : I (p+e)) (m : I p) :
    tensor r s h m =
      (∑ j : J p e, ∑ y : I p, w s j.2 * w (split p e r).1 j.1 * w (split p e r).2 y *
        psi p (p+e) (idx j + N (p+e)*y) (m+N p*h)) / scale p e := by
  unfold tensor coeff left ft
  simp_rw [Finset.mul_sum, Finset.sum_mul, separate p (p+e) _ _ _ _ (by lia)]
  apply congrArg (fun x : ℂ => x / scale p e)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def V1 (p e : ℕ) : Matrix (I (p+e) × I (p+e)) (I p × I p) ℂ :=
  Matrix.of fun x y => tensor x.1 y.1 x.2 y.2

def V2 (p e : ℕ) : Matrix (I (p+e) × I p) (I p × I (p+e)) ℂ :=
  Matrix.of fun x y => tensor x.1 y.1 y.2 x.2

def A (p e : ℕ) : Matrix (I (p+e) × I p) (J p e) ℂ :=
  Matrix.of fun x j => left j x.1 x.2

def B (p e : ℕ) : Matrix (J p e) (I p × I (p+e)) ℂ :=
  Matrix.of fun j y => w y.1 j.2 * high p (p+e) (idx j) y.2 / scale p e

theorem factor (p e : ℕ) : V2 p e = A p e * B p e := by
  ext x y
  simp only [V2, A, B, Matrix.of_apply, tensor, coeff, Matrix.mul_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma leftGram (j : J p e) (m l : I p) :
    ∑ r : I (p+e), conj (left j r m) * left j r l =
    if m = l then scale p e else 0 := by
  rw [← Equiv.sum_comp (split p e).symm, Fintype.sum_prod_type]
  unfold left
  simp only [Equiv.apply_symm_apply, map_mul, wc]
  simp_rw [mul_mul_mul_comm (w _ _ * _) _ (w _ _ * _), ← Finset.mul_sum, ftGram]
  split
  next h =>
    subst l
    simp_rw [mul_mul_mul_comm (w _ _) _ (w _ _), ww, one_mul, base,
      normPhase (root _ _) (by unfold N; positivity)]
    simp [scale, N, pow_add]
    ring
  next => simp

lemma lowGram (s t : I p) (e : ℕ) :
    ∑ j : J p e, w s j.2 * w t j.2 = if s = t then (N (p+e) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ws s, ws t, wort]
  simp [N, pow_add, mul_comm]

lemma total (s t m l : I p) (e : ℕ) :
    ∑ r : I (p+e), ∑ j : J p e, conj (coeff j r s m) * coeff j r t l =
      if (s,m) = (t,l) then scale p e * N (p+e) else 0 := by
  rw [Finset.sum_comm]
  unfold coeff
  simp only [map_mul, wc]
  simp_rw [mul_mul_mul_comm (conj (left _ _ _)) _ (left _ _ _), ← Finset.sum_mul, leftGram,
    ← Finset.mul_sum, lowGram]
  simp [mul_ite, ite_mul, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma nonzero (p e : ℕ) : scale p e ≠ 0 := by simp [scale, N]

theorem gram (p e : ℕ) : (V1 p e)ᴴ * V1 p e = (N e : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext ⟨s,m⟩ ⟨t,l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, V1, Matrix.of_apply, tensor, Complex.star_def,
    map_div₀, div_mul_div_comm, ← Finset.sum_div]
  simp_rw [contract (fun (j : J p e) (h : I (p+e)) => high p (p+e) (idx j) h) _ highOrt, ← Finset.mul_sum, total]
  split
  · have hn := nonzero p e
    simp only [scale, map_mul, map_natCast] at *
    simp [N, pow_add]
    field_simp
  · simp

theorem isometry (p : ℕ) : (V1 p 0)ᴴ * V1 p 0 = 1 := by simpa [N] using gram p 0

theorem square (p : ℕ) : V1 p 0 * (V1 p 0)ᴴ = 1 :=
  mul_eq_one_comm.mp (isometry p)

def normalized (p e : ℕ) := ((Real.sqrt (N e) : ℂ)⁻¹) • V1 p e

theorem normalized_isometry (p e : ℕ) :
    (normalized p e)ᴴ * normalized p e = 1 := by
  unfold normalized
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, gram, smul_smul,
    smul_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have h : (Real.sqrt (N e) : ℂ) ^ 2 = N e := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (N e))
  rw [← sq, inv_pow, h, inv_mul_cancel₀ (by simp [N]), one_smul]

end WD
