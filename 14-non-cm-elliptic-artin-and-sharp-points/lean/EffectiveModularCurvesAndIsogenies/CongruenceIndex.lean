module
public import EffectiveModularCurvesAndIsogenies.ProjectiveCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

def firstColumn {a : ℕ} (m : ℕ) (g : Gamma0 a) : ZMod m × ZMod m :=
  ((g.val 0 0 : ZMod m), (g.val 1 0 : ZMod m))

theorem coset_test {a m : ℕ} (g k : Gamma0 a) :
    (QuotientGroup.mk g : (Gamma0 a) ⧸ (Gamma0 m).subgroupOf (Gamma0 a)) =
      QuotientGroup.mk k ↔
    (firstColumn m g).1 * (firstColumn m k).2 =
      (firstColumn m g).2 * (firstColumn m k).1 := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Gamma0_mem]
  change (((g.val⁻¹ * k.val) 1 0 : ℤ) : ZMod m) = 0 ↔ _
  rw [coe_mul, (Matrix.two_mul_expl _ _).2.2.1, SL2_inv_expl]
  simp [firstColumn, neg_mul, neg_add_eq_zero]
  exact eq_comm

theorem relative_charts {a m : ℕ} [IsLocalRing (ZMod m)] (h : a.Coprime m) :
    (Gamma0 m).relIndex (Gamma0 a) = Nat.card (Chart m) := by
  choose f hf using chart_lift h
  let q := fun z => (QuotientGroup.mk (f z) : (Gamma0 a) ⧸ (Gamma0 m).subgroupOf (Gamma0 a))
  have hcol (z) : firstColumn m (f z) = column z := hf z
  have hi : Function.Injective q := by
    intro x y hxy
    have t := (coset_test (m:=m) (f x) (f y)).mp hxy
    rw [hcol, hcol] at t
    exact distinct_columns x y t
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    have hd := g.val.property
    rw [Matrix.det_fin_two] at hd
    have hd' := congrArg (fun x : ℤ => (x : ZMod m)) hd
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hd'
    obtain ⟨z,hz⟩ := column_cover _ _ _ _ hd'
    refine ⟨z, (coset_test (m:=m) (f z) g).mpr ?_⟩
    rw [hcol]
    exact hz
  exact Nat.card_congr (Equiv.ofBijective q ⟨hi,hs⟩).symm

theorem congruence_inf {a b : ℕ} (h : a.Coprime b) :
    Gamma0 (a*b) = Gamma0 a ⊓ Gamma0 b := by
  ext g
  simp only [Subgroup.mem_inf, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd]
  exact ⟨fun d => ⟨dvd_of_mul_right_dvd d, dvd_of_mul_left_dvd d⟩,
    fun d => h.mul_dvd_of_dvd_of_dvd d.1 d.2⟩

/-- Central signs already lie in the subgroup. -/
theorem congruence_index (n : ℕ) (hn : 0 < n) : (Gamma0 n).index = psi n := by
  unfold psi
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have h : Gamma0 1 = ⊤ := by ext; simp [eq_iff_true_of_subsingleton]
    rw [h, Subgroup.index_top, assemble_one]
  | prime_pow_mul a p e hp hd he ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero e := ⟨he.ne'⟩
    have ha : a ≠ 0 := by intro t; exact hd (t ▸ dvd_zero _)
    have hc := (hp.coprime_iff_not_dvd.mpr hd).pow_left e
    rw [congruence_inf hc, Subgroup.index_inf, relative_charts hc.symm, chart_card hp he,
      ih (Nat.pos_of_ne_zero ha), assemble_mul _ (pow_ne_zero _ hp.ne_zero) ha hc,
      assemble_power _ hp he]

#print axioms coset_test
#print axioms relative_charts
#print axioms congruence_inf
#print axioms congruence_index
end EffectiveModularCurvesAndIsogenies
