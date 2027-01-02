import LogFreeHybridLargeSieve.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]

theorem bessel (f : α → ι → ℂ) (x : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ a b, corr (f a) (f b) = if a = b then (r : ℂ) else 0) :
    (∑ a, ‖corr (f a) x‖ ^ 2) / r ≤ energy x := by
  let v := fun i => ∑ a, f a i * corr (f a) x
  have hv (a : α) : corr (f a) v = (r : ℂ) * corr (f a) x := by
    change (∑ i, star (f a i) * ∑ b, f b i * corr (f b) x) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ b, corr (f a) (f b) * corr (f b) x) = _
    simp_rw [h]
    simp
  have pair (y : ι → ℂ) :
      corr v y = ∑ a, star (corr (f a) x) * corr (f a) y := by
    change (∑ i, star (∑ a, f a i * corr (f a) x) * y i) = _
    simp_rw [star_sum, Finset.sum_mul, star_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rfl
  have aux (y : ι → ℂ) : corr y y = (energy y : ℂ) := by
    simp [corr, energy, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hvx : corr v x = (energy (fun a => corr (f a) x) : ℂ) := by
    rw [pair]
    simp [energy, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hvv : corr v v = (r : ℂ) * corr v x := by
    rw [pair, pair x]
    simp_rw [hv, Finset.mul_sum, mul_left_comm (star _) (r : ℂ)]
  have eq : energy (fun i => (r : ℂ)*x i - v i) =
      r^2 * energy x - r * energy (fun a => corr (f a) x) := by
    apply Complex.ofReal_injective
    have hxv : corr x v = star (corr v x) := by simp [corr, star_sum, mul_comm]
    push_cast
    rw [← aux, ← aux x, ← hvx]
    calc
      _ = (r : ℂ)^2 * corr x x - r * corr x v - r * corr v x + corr v v := by
        simp only [corr, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
        ring
      _ = _ := by rw [hxv, hvv, hvx]; simp
  have hn : 0 ≤ energy (fun i => (r : ℂ)*x i - v i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [eq] at hn
  apply (div_le_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hr
  unfold energy at *
  linarith

theorem chart (f : α → ι → ℂ) (x Px : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ a b, corr (f a) (f b) = if a = b then (r : ℂ) else 0)
    (hz : ∀ a, corr (f a) (fun i => x i - Px i) = 0) :
    (∑ a, ‖corr (f a) x‖ ^ 2) / r ≤ energy Px := by
  have e (a : α) : corr (f a) x = corr (f a) Px := by
    simpa [corr, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz a
  simp_rw [e]
  exact bessel f Px r hr h
end LogFreeHybridLargeSieve
