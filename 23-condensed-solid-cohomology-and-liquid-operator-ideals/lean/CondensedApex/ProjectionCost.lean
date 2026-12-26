import CondensedApex.ProjectionInjective
import CondensedDeep.IdentityDescent

/-! Unrestricted finite rank-one expansions. Both the sampled square
matrices and the exact correction are bucketed on their own spaces. -/

noncomputable section
namespace CondensedApex.Projection
open scoped Classical
open Module Finset
open CondensedAnalytic.OperatorIdeals.C3

def rate (K V W n D : ℝ) := 4 * (K^2 * W * n + V * n * (D/K))

lemma rescale {K z p D : ℝ} (hk : 0 < K) {s : ℝ}
    (hs : |s - K^2 * (p * z)| ≤ D*K) :
    |p * z - (K^2)⁻¹ * s| ≤ D/K := by
  rw [abs_sub_comm,inv_mul_eq_div,div_sub' (by positivity : K^2 ≠ 0),
    abs_div,abs_of_pos (by positivity : 0 < K^2)]
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)

variable {q : ℕ} [Fact q.Prime]
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Fintype U]
    [Module (ZMod q) U] [Module (ZMod q) V]
    {ι : Type} [Fintype ι]

lemma bill [Fintype (U →ₗ[ZMod q] U)] [Fintype (V →ₗ[ZMod q] U)]
    [Fintype (U →ₗ[ZMod q] V)] (hq : 3 ≤ q) {K : ℕ} (hK : 0 < K)
    {v : ℕ} (hc : Fintype.card (U →ₗ[ZMod q] V) = q^v)
    (g : ι → U →ₗ[ZMod q] V) :
    HalfCost (fun i j => full (g i - g j)) (rate K (Fintype.card (U →ₗ[ZMod q] V))
      (Fintype.card (U →ₗ[ZMod q] U)) (Fintype.card ι) ((v:ℝ)*q+2)) := by
  have hp : 0 < (K:ℝ) := by positivity
  let _ : NeZero (K^2) := ⟨(pow_pos hK _).ne'⟩
  obtain ⟨B,hB⟩ := full_table (U := U) (V := V) hq hK hc
  let f (k : Fin (K^2)) (i : ι) := (B k).comp (g i)
  let M (A : U →ₗ[ZMod q] V) := ((K:ℝ)^2)⁻¹ * ∑ k, full ((B k).comp A)
  let R (A : U →ₗ[ZMod q] V) := density q U * full A - M A
  have hm : HalfCost (fun i j => M (g i - g j))
      ((K:ℝ)^2 * Fintype.card (U →ₗ[ZMod q] U) * Fintype.card ι) := by
    have h := bucket_cost f (fun k x j => full (x - f k j)) zero_le_one
      (fun k x j => by rw [abs_of_nonneg (full_bounds _).1]; exact (full_bounds _).2)
    unfold bucket at h
    simpa only [M,f,LinearMap.comp_sub,Fintype.card_fin,Nat.cast_pow,mul_one] using h
  have hr : HalfCost (fun i j => R (g i - g j))
      ((Fintype.card (U →ₗ[ZMod q] V):ℝ) * Fintype.card ι * (((v:ℝ)*q+2)/K)) := by
    have h := bucket_cost (fun _ : Unit => g) (fun _ x j => R (x - g j))
      (by positivity : 0 ≤ ((v:ℝ)*q+2)/K) (fun _ x j => rescale hp (hB (x-g j)))
    unfold bucket at h
    simpa using h
  have h := CondensedDeep.Descent.append_cost hm hr
  have hd := (density_bounds (U := U) hq).1
  have hd' : 0 < density q U := by linarith
  have hs := h.scale (density q U)⁻¹
  have he (A : U →ₗ[ZMod q] V) :
      (density q U)⁻¹ * (M A + R A) = full A := by
    unfold R
    rw [add_sub_cancel,inv_mul_cancel_left₀ hd'.ne']
  simp only [he] at hs
  refine hs.mono ?_
  rw [abs_of_pos (inv_pos.mpr hd')]
  have hu : (density q U)⁻¹ ≤ 2 := (inv_le_comm₀ hd' (by norm_num)).mpr
    (by linarith only [hd])
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
  exact le_of_eq (by unfold rate; ring)

theorem rectangular (hq : 3 ≤ q) [Fintype V]
    {l b K : ℕ} (hl : finrank (ZMod q) U = l) (hb : finrank (ZMod q) V = b) (hK : 0 < K)
    (g : ι → U →ₗ[ZMod q] V) :
    HalfCost (fun i j => full (g i - g j))
      (rate K ((q:ℝ)^(l*b)) ((q:ℝ)^(l*l)) (Fintype.card ι) (((l:ℝ)*b)*q+2)) := by
  let _ := CondensedDeep.Grass.hom_finite (q := q) U U
  let _ := CondensedDeep.Grass.hom_finite (q := q) U V
  let _ := CondensedDeep.Grass.hom_finite (q := q) V U
  let _ := Fintype.ofFinite (U →ₗ[ZMod q] V)
  let _ := Fintype.ofFinite (U →ₗ[ZMod q] U)
  let _ := Fintype.ofFinite (V →ₗ[ZMod q] U)
  have hc : Fintype.card (U →ₗ[ZMod q] V) = q^(l*b) := by
    rw [Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,hl,hb]
  have hd : Fintype.card (U →ₗ[ZMod q] U) = q^(l*l) := by
    rw [Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,hl]
  simpa only [hc,hd,Nat.cast_pow,Nat.cast_mul] using bill hq hK hc g

end CondensedApex.Projection
