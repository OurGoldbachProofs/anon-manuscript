import PoissonMaster.SignedGram

/-! A finite Wick basis on a sequence of finite spaces. No convergence of the
signed Gram outside the zero zone is imposed. -/
namespace PoissonMaster
open Finset Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

structure WickSystem (ι : Type*) (Ω : ℕ → Type*) where
  weight : ∀ n, Ω n → ℝ
  nonnegative : ∀ n d, 0 ≤ weight n d
  sign : ∀ n, Ω n → ℝ
  unit : ∀ n d, |sign n d| ≤ 1
  basis : ∀ n, Ω n → ι → ℝ

namespace WickSystem
variable (W : WickSystem ι Ω)

def mean (n : ℕ) (f : Ω n → ℝ) := ∑ d, W.weight n d * f d
def amplitude (v : ι → ℝ) (n : ℕ) (d : Ω n) := ∑ i, v i * W.basis n d i
def energy (v : ι → ℝ) (n : ℕ) := W.mean n (fun d => W.amplitude v n d ^ 2)
def gram (n : ℕ) (i j : ι) :=
  W.mean n (fun d => W.sign n d * W.basis n d i * W.basis n d j)
def signed (u v : ι → ℝ) (n : ℕ) :=
  W.mean n (fun d => W.sign n d * W.amplitude u n d * W.amplitude v n d)
def pair (A : ι → ι → ℝ) (u v : ι → ℝ) :=
  ∑ i, u i * ∑ j, A i j * v j

def WickPairing : Prop := ∀ v : ι → ℝ, Tendsto (W.energy v) atTop (𝓝 (∑ i, v i ^ 2))

theorem signedPair (u v : ι → ℝ) (n : ℕ) : W.signed u v n = pair (W.gram n) u v := by
  unfold signed pair gram mean amplitude
  simp only [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  ring

theorem signedYoung (u v : ι → ℝ) (n : ℕ) :
    2 * |W.signed u v n| ≤ W.energy u n + W.energy v n := by
  unfold signed energy mean
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have k := W.nonnegative n d
  have hl := mul_le_mul_of_nonneg_right (W.unit n d)
    (show 0 ≤ |W.amplitude u n d| * |W.amplitude v n d| by positivity)
  have hs : 2 * (|W.sign n d| * |W.amplitude u n d| * |W.amplitude v n d|) ≤
      W.amplitude u n d ^ 2 + W.amplitude v n d ^ 2 := by
    linarith only [hl,sq_nonneg (|W.amplitude u n d| - |W.amplitude v n d|),
      sq_abs (W.amplitude u n d),sq_abs (W.amplitude v n d)]
  simp only [abs_mul,abs_of_nonneg k]
  linarith only [mul_le_mul_of_nonneg_left hs k]

theorem gramBounded (hw : W.WickPairing) (i j : ι) : ∃ C : ℝ, ∀ n, |W.gram n i j| ≤ C := by
  classical
  let e := fun (i k : ι) => if k = i then (1:ℝ) else 0
  obtain ⟨C,hC⟩ := ((hw (e i)).add (hw (e j))).bddAbove_range
  refine ⟨C/2, fun n => ?_⟩
  have h := W.signedYoung (e i) (e j) n
  rw [signedPair] at h
  simp [pair,e] at h
  have h' : W.energy (e i) n + W.energy (e j) n ≤ C := hC (Set.mem_range_self n)
  linarith

theorem gramSubsequence (hw : W.WickPairing) (φ : ℕ → ℕ) :
    ∃ A : ι → ι → ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (W.gram ∘ φ ∘ ψ) atTop (𝓝 A) := by
  choose C hC using W.gramBounded hw
  have comp := isCompact_univ_pi (fun i => isCompact_univ_pi
    (fun j => isCompact_Icc (a := -C i j) (b := C i j)))
  obtain ⟨A,_,ψ,hψ,h⟩ := comp.tendsto_subseq (x := W.gram ∘ φ) (by
    intro n
    exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => abs_le.mp (hC i j (φ n)))
  exact ⟨A,ψ,hψ,h⟩

theorem signedLimit {A : ι → ι → ℝ} {φ : ℕ → ℕ}
    (hA : Tendsto (W.gram ∘ φ) atTop (𝓝 A)) (u v : ι → ℝ) :
    Tendsto (W.signed u v ∘ φ) atTop (𝓝 (pair A u v)) := by
  simp only [Function.comp_def,signedPair,pair]
  exact tendsto_finsetSum _ fun i _ => Tendsto.const_mul _
    (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j).mul_const _)

theorem limitContraction (hw : W.WickPairing) {A : ι → ι → ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hA : Tendsto (W.gram ∘ φ) atTop (𝓝 A)) :
    Contractive (Matrix.of A) := by
  intro v
  let u := (Matrix.of A).mulVec v
  have h := le_of_tendsto_of_tendsto ((W.signedLimit hA u v).abs.const_mul 2)
    (((hw u).comp hφ).add ((hw v).comp hφ)) (Eventually.of_forall fun n => W.signedYoung u v (φ n))
  have id : pair A u v = ∑ i, (u i)^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    rfl
  rw [id] at h
  change ∑ i, u i^2 ≤ _
  linarith only [h, le_abs_self (∑ i, u i^2)]

/-- The cost can vanish at the empty layer. On every subcritical pair
the signed entry converges to zero. -/
theorem eventualPenalty (hw : W.WickPairing) (w v : ι → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (hz : ∀ i j, w i*w j < 1 → Tendsto (fun n => W.gram n i j) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, |W.signed v v n| < (∑ i, w i*v i^2) + ε := by
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨A,ψ,hψ,hA⟩ := W.gramSubsequence hw φ
  have sub := (hφ.comp hψ).tendsto_atTop
  have hc := W.limitContraction hw sub hA
  have zone (i j : ι) (h : Matrix.of A i j ≠ 0) : 1 ≤ w i*w j := by
    by_contra! hlt
    exact h (tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j)
      ((hz i j hlt).comp sub))
  have bound : |pair A v v| ≤ ∑ i, w i*v i^2 := signedGram (Matrix.of A) hc w v h0 zone
  have lt := (W.signedLimit hA v v).abs.eventually_lt_const
    (bound.trans_lt (lt_add_of_pos_right _ he))
  obtain ⟨n,hn⟩ := lt.exists
  exact hf (ψ n) hn

end WickSystem
end
end PoissonMaster
