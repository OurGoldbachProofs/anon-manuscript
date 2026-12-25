import AffineShiftedStrip.SeriesInfinite

/-! Unordered Euler products in the coefficient topology. All products
are indexed by the actual monic irreducibles, including the two binary
places. -/
namespace AffineShiftedStrip.Places
open Singular PowerSeries Finset Filter
open scoped Classical Topology PowerSeries.WithPiTopology
noncomputable section
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] {h c : Polynomial K}
variable {s : Finset (Place K)}

theorem invisible {f : Place K → ℝ⟦X⟧} {r : ℕ} (A : ℝ⟦X⟧)
    (hs : ∀ i ∈ s, r < deg i ∧ ∃ W, f i = 1 + W * X ^ deg i) :
    coeff r (A * ∏ i ∈ s, f i) = coeff r A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hr,W,hw⟩ := hs i (mem_insert_self i _)
    rw [prod_insert hi,mul_comm (f i),← mul_assoc,hw,mul_add,mul_one,← mul_assoc,
      map_add,coeff_mul_X_pow',ite_eq_right (not_le.mpr hr),add_zero]
    exact ih (fun j hj => hs j (mem_insert_of_mem hj))

variable [Fintype K]

def baseAt (h : Polynomial K) (P : Place K) := localBase (norm P) (divides h P)

theorem global_base (hh : h ≠ 0) (hs : ∀ P, deg P ≤ max 1 h.natDegree → P ∈ s) :
    HasProd (baseAt h) (globalB s h) := by
  let f := fun i : Place K => baseAt h i / neutral (norm i)
  have he (i : Place K) (hi : i ∉ s) : f i = 1 := by
    have hn : norm i ≠ 2 := fun e => hi (hs i ((two_degree i e).2.trans_le (le_max_left _ _)))
    have hd : ¬ divides h i :=
      fun e => hi (hs i ((Polynomial.natDegree_le_of_dvd e hh).trans (le_max_right _ _)))
    have hp := base_pos (lt_of_le_of_ne (norm_ge i) (Ne.symm hn))
    simp [f,baseAt,localBase,neutral,hn,hd,hp.ne']
  have hp : HasProd f (∏ i ∈ s, f i) := hasProd_prod_of_ne_finset_one he
  have hx := (convergence K).1.mul hp
  have he' : (fun i => neutral (norm i) * f i) = baseAt h :=
    funext fun i => mul_div_cancel₀ _ (neutral_bounds (norm_ge i)).1.ne'
  rw [he',← prod_attach s f] at hx
  unfold f at hx
  rw [prod_div_distrib] at hx
  rw [globalB,← base_product (normOn s) (fun i => norm_ge i.1),tail,div_mul_eq_mul_div,
    mul_div_assoc]
  exact hx

def BInf (h : Polynomial K) := ∏' P, baseAt h P

theorem BInf_eq (hh : h ≠ 0) {r : ℕ} (hs : Covers s h c r) : BInf h = globalB s h :=
  (global_base hh (fun P hp => hs P (by omega))).tprod_eq

theorem BInf_pos (hh : h ≠ 0) : 0 < BInf h := by
  rw [BInf_eq hh (canonical_cover h 1 0)]
  exact globalB_pos _ _

/-- Any cofinal directed family of low-degree tables gives the same limit.
For each coefficient the full net is eventually constant. -/
theorem euler_converges (f : Place K → ℝ⟦X⟧) (b : ℕ)
    (h : ∀ i, b < deg i → ∃ W, f i = 1 + W * X ^ deg i) : Multipliable f := by
  let g := PowerSeries.mk fun r => coeff r (∏ i ∈ table K (max b r), f i)
  refine ⟨g, ?_⟩
  change Tendsto (fun s : Finset (Place K) => ∏ i ∈ s, f i) atTop (𝓝 g)
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro r
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (table K (max b r))] with s hs
  unfold g
  rw [← prod_sdiff hs,mul_comm,coeff_mk]
  apply invisible
  intro i hi
  have hl : max b r < deg i := lt_of_not_ge fun e => (mem_sdiff.mp hi).2 ((mem_table i _).mpr e)
  exact ⟨by omega,h i (by omega)⟩

def shiftedAt (h c : Polynomial K) (P : Place K) :=
  adjusted (norm P) (deg P) (divides h P) (divides c P)

theorem shifted_converges (h : Polynomial K) (hc : c ≠ 0) : Multipliable (shiftedAt h c) := by
  apply euler_converges _ (max 1 c.natDegree)
  intro i hi
  have hn : norm i ≠ 2 := fun e => by have := (two_degree i e).2; omega
  have hd : ¬ divides c i := fun e => by have : deg i ≤ c.natDegree := Polynomial.natDegree_le_of_dvd e hc; omega
  by_cases ht : divides h i
  · exact ⟨0,by simp [shiftedAt,adjusted,ht]⟩
  exact ⟨C (1/(norm i-2)),by simp [shiftedAt,adjusted,ht,hn,hd]⟩

theorem shifted_euler (hh : h ≠ 0) (hc : c ≠ 0) (hcop : IsCoprime h c) :
    F h c = C (BInf h) * (∏' P, shiftedAt h c P) * (1-C (Fintype.card K:ℝ)*X)⁻¹ := by
  have ht : Tendsto (fun s : Finset (Place K) =>
      ∏ P ∈ s, shiftedAt h c P) atTop (𝓝 (∏' P, shiftedAt h c P)) :=
    (shifted_converges h hc).hasProd
  apply tendsto_nhds_unique _ ((ht.const_mul _).mul_const _)
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro r
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (table K (max 1 (max c.natDegree (h.natDegree+r))))] with s hs
  have cov : Covers s h c r := fun P hp => hs (canonical_cover h c r P hp)
  rw [BInf_eq hh cov,← prod_attach s (shiftedAt h c)]
  exact (shifted_F s hh hc cov hcop).symm

def extraAt (h : Polynomial K) (P : Place K) : ℝ⟦X⟧ :=
  if norm P ≠ 2 ∧ ¬ divides h P then 1 + C (1/(norm P-2)) * X^(deg P) else 1

theorem extra_converges (h : Polynomial K) : Multipliable (extraAt h) := by
  apply euler_converges _ 0
  intro i _
  unfold extraAt
  split
  · exact ⟨_,rfl⟩
  exact ⟨0,by simp⟩

def missingAt (h : Polynomial K) (P : Place K) : ℝ⟦X⟧ :=
  if norm P = 2 ∧ ¬ divides h P then X else 1

def binaryShift (h : Polynomial K) :=
  missing (normOn (table K 1)) (divOn (table K 1) h)

theorem missing_prod (h : Polynomial K) : HasProd (missingAt h) (X ^ binaryShift h) := by
  have he (i : Place K) (hi : i ∉ table K 1) : missingAt h i = 1 := by
    have hn : norm i ≠ 2 := fun e => hi ((mem_table i _).mpr (two_degree i e).2.le)
    simp [missingAt,hn]
  have ht : HasProd (missingAt h) (∏ i ∈ table K 1, missingAt h i) := hasProd_prod_of_ne_finset_one he
  rw [← prod_attach (table K 1) (missingAt h)] at ht
  rw [binaryShift,missing,twos,← prod_const,filter_filter,prod_filter]
  exact ht

/-- Exact generating series with B, the binary shift and the infinite
product over all nonbinary places not dividing h. -/
theorem ordinary_euler (hh : h ≠ 0) :
    F h 1 = C (BInf h) * X ^ binaryShift h * (∏' P, extraAt h P) *
      (1-C (Fintype.card K:ℝ)*X)⁻¹ := by
  have ht := (missing_prod h).mul (extra_converges h).hasProd
  have eq : (fun i => missingAt h i * extraAt h i) = shiftedAt h 1 := by
    funext i
    have hd : ¬ divides 1 i := fun e => i.2.2.not_isUnit (isUnit_iff_dvd_one.mpr e)
    by_cases h₂ : norm i = 2
    · have hj := (two_degree i h₂).2
      by_cases hi : divides h i <;> simp [missingAt,extraAt,shiftedAt,adjusted,hi,h₂,hj,hd]
    by_cases hi : divides h i <;> simp [missingAt,extraAt,shiftedAt,adjusted,hi,h₂,hd]
  rw [eq] at ht
  rw [shifted_euler (c := 1) hh one_ne_zero ⟨0,1,by simp⟩,ht.tprod_eq,← mul_assoc]

end
end AffineShiftedStrip.Places
