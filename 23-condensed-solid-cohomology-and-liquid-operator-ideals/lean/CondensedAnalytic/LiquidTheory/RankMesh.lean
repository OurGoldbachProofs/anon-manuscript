import CondensedAnalytic.LiquidTheory.SignCounting

/-! A uniform grid for bounded factorizations in the entry norm. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L : ℕ}

abbrev Mesh (L : ℕ) := Fin (2*L+1)
def mesh (L : ℕ) (i : Mesh L) := (i.val : ℝ)/L - 1

lemma round (hL : 0 < L) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i : Mesh L, |x - mesh L i| ≤ (L:ℝ)⁻¹ ∧ |mesh L i| ≤ 1 := by
  rw [abs_le] at hx
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  let t := (x+1)*L
  have ht : 0 ≤ t := mul_nonneg (by linarith [hx.1]) h.le
  have ht' : t ≤ (↑(2*L) : ℝ) := by unfold t; push_cast; nlinarith [hx.2]
  have hi : ⌊t⌋₊ ≤ 2*L := by exact_mod_cast ((Nat.floor_le ht).trans ht')
  let i : Mesh L := ⟨⌊t⌋₊,Nat.lt_succ_of_le hi⟩
  have hu : mesh L i ≤ x := by
    rw [mesh,sub_le_iff_le_add,div_le_iff₀ h]
    exact Nat.floor_le ht
  have hl : -1 ≤ mesh L i := by
    have he : 0 ≤ (i.val : ℝ) / L := by positivity
    rw [mesh]; linarith
  refine ⟨i,?_,abs_le.mpr ⟨hl,hu.trans hx.2⟩⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu),mesh,← one_div]
  field_simp
  have he : (x+1)*(L:ℝ) < i.val + 1 := Nat.lt_floor_add_one t
  linarith

lemma scaled (hL : 0 < L) {M x : ℝ} (hm : 0 < M) (hx : |x| ≤ M) :
    ∃ i : Mesh L, |x - M * mesh L i| ≤ M / L ∧ |M * mesh L i| ≤ M := by
  have he : |x/M| ≤ 1 := by rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,one_mul]; exact hx
  obtain ⟨i,hi,hi'⟩ := round hL he
  refine ⟨i,?_,?_⟩
  · have ht : x - M * mesh L i = M * (x/M - mesh L i) := by
      rw [mul_sub,mul_div_cancel₀ _ hm.ne']
    rw [ht,abs_mul,abs_of_pos hm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi hm.le
  rw [abs_mul,abs_of_pos hm]
  exact mul_le_of_le_one_right hm.le hi'

abbrev Coordinates (n k L : ℕ) := (Fin k → Fin n → Mesh L) × (Fin k → Fin n → Mesh L)
abbrev Square (n : ℕ) := Fin n × Fin n

def synth (M : ℝ) (c : Coordinates n k L) (z : Square n) :=
  ∑ h, M * mesh L (c.1 h z.1) * mesh L (c.2 h z.2)

def contract (f g : Fin k → Fin n → ℝ) (z : Square n) :=
  ∑ h, f h z.1 * g h z.2

lemma product_error {x y u v M : ℝ} (hx : |x-u| ≤ M/L) (hu : |u| ≤ M)
    (hy : |y-v| ≤ (L:ℝ)⁻¹) (hv : |y| ≤ 1) :
    |x*y - u*v| ≤ 2*M/L := by
  rw [show x*y-u*v = (x-u)*y+u*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hx)
    (mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu))).trans_eq (by ring)

theorem approximation {M : ℝ} (hm : 0 < M) (hL : 0 < L) (hd : 4*k*M ≤ (L:ℝ))
    (f g : Fin k → Fin n → ℝ) (hf : ∀ h i, |f h i| ≤ M) (hg : ∀ h j, |g h j| ≤ 1) :
    ∃ c : Coordinates n k L, ∀ z, |contract f g z - synth M c z| ≤ 1/2 := by
  choose u hu hu' using fun h i => scaled hL hm (hf h i)
  choose v hv _ using fun h j => round hL (hg h j)
  refine ⟨(u,v),fun z => ?_⟩
  rw [contract,synth,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ =>
    product_error (L := L) (hu h z.1) (hu' h z.1) (hv h z.2) (hg h z.2)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : 0 < (L:ℝ) := by exact_mod_cast hL
  field_simp
  linarith

end CondensedAnalytic.LiquidTheory.Rigidity
