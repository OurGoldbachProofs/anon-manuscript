import CondensedApex.ProjectionSignal

/-! At an active level the coefficient vector has bounded energy. In
contrast, the open profile is detected through coarser square keys. -/

noncomputable section
namespace CondensedApex.Projection
open Finset Module
open CondensedDeep CondensedDeep.Newton CondensedDeep.Grass
open scoped Classical

variable {q r l t : ℕ}

lemma cancel_powers (hq : 3 ≤ q) (hl : l ≤ r) (ht : t ≤ l) :
    (Layers.colors q l (2*r-l) t : ℝ) * (node q l t ^ r)^2 ≤ 1 := by
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp' : 0 < (q:ℝ) := by linarith
  have he : node q l t = (1 : ℝ) / (q:ℝ)^(l-t) := by
    rw [node,div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.add_sub_of_le ht,one_mul]
  rw [he,Layers.colors,Nat.cast_pow,div_pow,one_pow,div_pow,one_pow,← pow_mul,← pow_mul,
    ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  refine pow_le_pow_right₀ hp ?_
  rw [mul_comm r 2]
  exact Nat.mul_le_mul_left _ (by omega)

variable [Fact q.Prime]
    {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Fintype U] [Fintype V] [Module (ZMod q) U] [Module (ZMod q) V]
    [Fintype (U →ₗ[ZMod q] V)]

theorem weight_energy (hq : 3 ≤ q) (hl : l ≤ r)
    (hu : finrank (ZMod q) U = l) (hv : finrank (ZMod q) V = 2*r-l)
    (Y : U →ₗ[ZMod q] V) (f : ℕ → ℝ) (hf : ∀ z ≤ l, |f z| ≤ node q l z ^ r) :
    ∑ X : U →ₗ[ZMod q] V, f (finrank (ZMod q) (X-Y).ker) ^ 2 ≤ 64*((l:ℝ)+1) := by
  let m (X : U →ₗ[ZMod q] V) := finrank (ZMod q) (X-Y).ker
  let S (t : ℕ) := univ.filter (fun X => m X = t)
  have he (t : ℕ) (ht : t ∈ range (l+1)) : ∑ X ∈ S t, (f (m X))^2 ≤ 64 := by
    have ht' : t ≤ l := Nat.le_of_lt_succ (mem_range.mp ht)
    have hs := Layers.tail hq hu hv (by omega) ht' Y
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hs
    have hc : ((S t).card:ℝ) ≤ 64 * Layers.colors q l (2*r-l) t := by
      have hsub : S t ⊆ univ.filter (fun X => t ≤ m X) :=
        fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.ge⟩
      exact_mod_cast (card_le_card hsub).trans hs
    have hh : f t ^ 2 ≤ (node q l t ^ r)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf t ht') 2
    have he' := sum_congr (s₁ := S t) rfl (fun X hx =>
      congrArg (fun z => f z ^ 2) (mem_filter.mp hx).2)
    rw [he',sum_const,nsmul_eq_mul]
    refine (mul_le_mul hc hh (sq_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (cancel_powers hq hl ht')
  calc
    _ = ∑ t ∈ range (l+1), ∑ X ∈ S t, (f (m X))^2 := by
      simp only [S,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun X _ => by
        have hh : m X < l+1 := Nat.lt_succ_of_le ((X-Y).ker.finrank_le.trans hu.le)
        rw [sum_ite_eq,ite_eq_left (mem_range.mpr hh)]
    _ ≤ ∑ _t ∈ range (l+1), (64:ℝ) := sum_le_sum he
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

section

variable {I J : Type} [Fintype I] [Fintype J]

def compress (π : I → J) (z : I → ℝ) (j : J) :=
  ∑ i, if π i = j then z i else 0

lemma compressed_measurement (π : I → J) (z : I → ℝ) (g : J → ℝ) :
    (∑ i, z i * g (π i)) = ∑ j, compress π z j * g j := by
  simp only [compress,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset J))]
  simp

theorem compression_estimate {T : Type} [Fintype T] (π : T → I → J)
    (z f : I → ℝ) (g : T → J → ℝ) {p e : ℝ}
    (hg : ∀ t j, |g t j| ≤ 1)
    (he : ∀ i, |p * f i - ∑ t, g t (π t i)| ≤ e) :
    |p * ∑ i, z i * f i| ≤
      (∑ t, ∑ j, |compress (π t) z j|) + (∑ i, |z i|)*e := by
  let d (i : I) := p*f i - ∑ t, g t (π t i)
  have hsum : p * ∑ i, z i * f i =
      (∑ t, ∑ j, compress (π t) z j * g t j) + ∑ i, z i * d i := by
    simp_rw [← compressed_measurement]
    rw [sum_comm (s := (univ : Finset T)),← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_sum]; unfold d; ring
  rw [hsum]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_))
    ((abs_sum_le_sum_abs _ _).trans ?_))
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg t j)
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

end

theorem simultaneous {S T : Type} [AddCommGroup S] [AddCommGroup T] [Fintype S]
    [Module (ZMod q) S] [Module (ZMod q) T] [Fintype (S →ₗ[ZMod q] S)]
    [Fintype (S →ₗ[ZMod q] T)] [Fintype (T →ₗ[ZMod q] S)]
    (hq : 3 ≤ q) {K : ℕ} (hK : 0 < K) {v : ℕ} (hc : Fintype.card (S →ₗ[ZMod q] T) = q^v) :
    ∃ B : Fin (K^2) → T →ₗ[ZMod q] S, ∀ (Y : S →ₗ[ZMod q] T)
      (z : (S →ₗ[ZMod q] T) → ℝ),
      |(K:ℝ)^2 * density q S * ∑ X, z X * full (X-Y)| ≤
        (∑ i, ∑ j, |compress (fun X => (B i).comp X) z j|) +
          (∑ X, |z X|)*(((v:ℝ)*q+2)*K) := by
  obtain ⟨B,hB⟩ := full_table (U := S) (V := T) hq hK hc
  refine ⟨B,fun Y z => compression_estimate (fun i X => (B i).comp X) z
    (fun X => full (X-Y)) (fun i j => full (j-(B i).comp Y)) ?_ ?_⟩
  · intro i j
    rw [abs_of_nonneg (full_bounds _).1]
    exact (full_bounds _).2
  intro X
  rw [abs_sub_comm,mul_assoc]
  simpa only [LinearMap.comp_sub] using hB (X-Y)

end CondensedApex.Projection
