import PoissonMaster.Jacobi
import Mathlib.Analysis.Matrix.Spectrum

/-! A finite law on real spectral atoms. Pairing it with an independent fair
sign preserves all the prescribed scalar moments and kills each signed moment. -/
namespace PoissonMaster
namespace Gaussian
open Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem spectral_power {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (H : A.IsHermitian) (o : Fin n) (k : ℕ) :
    (A^k) o o = ∑ i, ((H.eigenvectorUnitary.val o i)^2) * H.eigenvalues i ^ k := by
  conv_lhs => rw [H.spectral_theorem, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply,
    Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply,star_trivial,Pi.pow_apply,RCLike.ofReal_real_eq_id]
  simp only [Function.comp_apply,id_eq]
  ring

structure MatchingLaw (n D : ℕ) (μ σ R : ℝ) where
  mass : Fin n → ℝ
  atom : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  above : ∀ i, R < atom i
  moments : ∀ k : ℕ, k ≤ D →
    (∑ i, mass i * atom i ^ k) = ∫ x, (μ + σ*x)^k ∂standard

def spectralLaw {n D : ℕ} (hn : 0 < n) (hd : D ≤ 2*n-1) (μ σ R : ℝ)
    (support : ∀ e, Module.End.HasEigenvalue (Matrix.toLin' (hermite n μ σ)) e → R < e) :
    MatchingLaw n D μ σ R :=
  let H := isHermitian_iff_isSymm.mpr (hermiteSymm n μ σ)
  let o : Fin n := ⟨0, hn⟩
  { mass := fun i => H.eigenvectorUnitary.val o i ^ 2
    atom := H.eigenvalues
    nonnegative := fun _ => sq_nonneg _
    total := by simpa only [pow_zero,Matrix.one_apply_eq,mul_one] using (spectral_power H o 0).symm
    above := fun i => support _ (by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin']
      exact H.eigenvalues_mem_spectrum_real i)
    moments := fun k hk => (spectral_power H o k).symm.trans
      (jacobi_moment o rfl μ σ k (hk.trans hd)) }

theorem fair_sign {n D : ℕ} {μ σ R : ℝ} (M : MatchingLaw n D μ σ R)
    (k : ℕ) (hk : k ≤ D) :
    (∑ i, ∑ _b : Bool, M.mass i/2 * M.atom i ^ k) = (∫ x, (μ + σ*x)^k ∂standard) ∧
    (∑ i, ∑ b : Bool, M.mass i/2 * (if b then 1 else -1) * M.atom i ^ k) = 0 := by
  constructor
  · rw [← M.moments k hk]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    ring
  · apply sum_eq_zero
    intro i _
    rw [Fintype.sum_bool]
    simp

theorem linear_floor (K q a M : ℝ) (hk : 0 < K) (hl : q < K) (hq : 0 ≤ q)
    (hm : 1 ≤ a*M) (ha : K*a ≤ 1) (ha' : 0 < a) : K-q ≤ M-q*a*M := by
  have hM : K ≤ M := (mul_le_mul_iff_left₀ ha').mp (by
    linarith only [hm,ha])
  have hM' := hk.le.trans hM
  have hprod : K*(q*a*M) ≤ q*M := by
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hq hM')]
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [hprod,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hM)]

theorem truncated_floor (n : ℕ) (D c a M σ : ℝ) (hd : 0 < D)
    (hdn : 2*((n-1:ℕ):ℝ) ≤ D) (hc : 0 < c) (ha : 0 < a)
    (hbudget : D*a ≤ c) (hm : 1 ≤ a*M) (hs : σ ≤ Real.sqrt 2 * a * M)
    (hl : 2*Real.sqrt D < D/c) :
    D/c - 2*Real.sqrt D ≤ M - 2*Real.sqrt (n-1:ℕ)*σ := by
  have hM : 0 ≤ a*M := by linarith
  have hle : (D/c)*a ≤ 1 := by rwa [div_mul_eq_mul_div, div_le_iff₀ hc,one_mul]
  have h := linear_floor _ _ _ _ (div_pos hd hc) hl (by positivity) hm hle ha
  refine h.trans (sub_le_sub_left ?_ _)
  calc
    _ ≤ 2*Real.sqrt (n-1:ℕ)*(Real.sqrt 2*a*M) := by gcongr
    _ = 2*Real.sqrt (2*((n-1:ℕ):ℝ))*(a*M) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ ≤ 2*Real.sqrt D*(a*M) := by gcongr
    _ = _ := by ring

def mixedLaw (D : ℕ) (a M σ : ℝ) (hD : 3 ≤ D) (ha : 0 < a)
    (hbudget : D*a ≤ wall 2) (hm : 1 ≤ a*M)
    (hs : 0 ≤ σ) (hu : σ ≤ Real.sqrt 2*a*M) :
    MatchingLaw (D/2+1) D (M+1/2) σ 3 :=
  spectralLaw (by omega) (by omega) _ _ _ (fun e he => by
    have h := scalarSO D (by exact_mod_cast hD)
    have hl := truncated_floor (D/2+1) D (wall 2) a M σ (by exact_mod_cast (by omega : 0 < D))
      (by exact_mod_cast (by omega : 2*(D/2+1-1) ≤ D)) (wallRoot _ (by norm_num)).1 ha
      hbudget hm hu (by linarith)
    linarith only [h,hl,hermiteFloor _ _ _ _ hs he])

def symplecticLaw (D : ℕ) (a M σ : ℝ) (hD : 2 ≤ D) (ha : 0 < a)
    (hbudget : D*a ≤ wall (5/2)) (hm : 1 ≤ a*M)
    (hs : 0 ≤ σ) (hu : σ ≤ Real.sqrt 2*a*M) :
    MatchingLaw (D/2+1) D (M-1/2) σ 2 :=
  spectralLaw (by omega) (by omega) _ _ _ (fun e he => by
    have h := scalarUSp D (by exact_mod_cast hD)
    have hl := truncated_floor (D/2+1) D (wall (5/2)) a M σ (by exact_mod_cast (by omega : 0 < D))
      (by exact_mod_cast (by omega : 2*(D/2+1-1) ≤ D)) (wallRoot _ (by norm_num)).1 ha
      hbudget hm hu (by linarith)
    linarith only [h,hl,hermiteFloor _ _ _ _ hs he])

theorem secondFloor (μ σ e : ℝ) (hs : 0 ≤ σ)
    (he : Module.End.HasEigenvalue (Matrix.toLin' (hermite 2 μ σ)) e) :
    μ - σ ≤ e := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm', Real.norm_eq_abs,
    show hermite 2 μ σ i i = μ by simp [hermite]] at hi
  have hf : ∑ j ∈ univ.erase i, ‖hermite 2 μ σ i j‖ = σ := by
    rw [← filter_ne]
    simp only [sum_filter,Fin.sum_univ_two]
    fin_cases i <;> simp [hermite,Real.norm_eq_abs,abs_of_nonneg hs]
  rw [hf] at hi
  linarith only [hi,le_abs_self (μ-e)]

def mixedSecond (a M σ : ℝ) (ha : 0 < a)
    (hbudget : 2*a ≤ wall 2) (hm : 1 ≤ a*M)
    (hs : 0 ≤ σ) (hu : σ ≤ Real.sqrt 2*a*M) :
    MatchingLaw 2 2 (M+1/2) σ 3 :=
  spectralLaw (by norm_num) (by norm_num) _ _ _ (fun e he => by
    have hc := (wallRoot 2 (by norm_num)).1
    have h := scalarSOSecond.2
    have hl := linear_floor (2/wall 2) (Real.sqrt 2) a M (by positivity) (by linarith)
      (by positivity) hm (by rwa [div_mul_eq_mul_div, div_le_iff₀ hc,one_mul]) ha
    linarith only [h,hl,hu,secondFloor _ _ _ hs he])

end
end Gaussian
end PoissonMaster
