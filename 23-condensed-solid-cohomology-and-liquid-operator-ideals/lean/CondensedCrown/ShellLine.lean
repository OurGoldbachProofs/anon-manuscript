import CondensedZenith.DirectMatrix
import CondensedZenith.FakeRank

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

/-- The diagonal value is one. All other entries are prescribed by the
vanishing sum on a coset of every one-column variation. -/
def weight (q b r : ℕ) : ℝ :=
  ∏ i ∈ range r, (-(q:ℝ)^i / ((q:ℝ)^b - (q:ℝ)^i))

lemma cancel {q : ℕ} (hq : 3 ≤ q) {b r : ℕ} (hr : r < b) :
    (q:ℝ)^r * weight q b r + ((q:ℝ)^b - (q:ℝ)^r) * weight q b (r+1) = 0 := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hh := sub_pos.mpr (pow_lt_pow_right₀ h hr)
  rw [weight,weight,prod_range_succ]
  field_simp
  ring

variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

abbrev height (A : U →ₗ[ZMod q] Y) := finrank (ZMod q) (LinearMap.range A)

omit [Fintype U] [Fintype Y] in
lemma extra (A : U →ₗ[ZMod q] Y) (L : U →ₗ[ZMod q] ZMod q) (v : U) (hv : L v = 1) (y : Y) :
    LinearMap.range (A + L.smulRight y) =
      LinearMap.range (A.domRestrict L.ker) ⊔ Submodule.span (ZMod q) {A v + y} := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : x - L x • v ∈ L.ker := by simp [LinearMap.mem_ker,hv]
    refine Submodule.mem_sup.mpr ⟨A (x - L x • v),⟨⟨_,hx⟩,rfl⟩,L x • (A v + y),
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),?_⟩
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply,map_sub,map_smul,smul_add]
    abel
  apply sup_le
  · rintro _ ⟨⟨x,hx⟩,rfl⟩
    exact ⟨x,by simp [LinearMap.mem_ker.mp hx]⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v,by simp [hv]⟩

theorem balance (hq : 3 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hb : l ≤ b) (A : U →ₗ[ZMod q] Y)
    (L : U →ₗ[ZMod q] ZMod q) (v : U) (hv : L v = 1) :
    ∑ y : Y, weight q b (height (A + L.smulRight y)) = 0 := by
  let S := LinearMap.range (A.domRestrict L.ker)
  let r := finrank (ZMod q) S
  have hlt : L.ker < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    have : v ∈ L.ker := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (hv.symm.trans (LinearMap.mem_ker.mp this))
  have hr : r < b := ((LinearMap.finrank_range_le (A.domRestrict L.ker)).trans_lt
    (Submodule.finrank_lt_finrank_of_lt hlt)).trans_le (by simpa [hu])
  let g (z : Y) := if z ∈ S then weight q b r else weight q b (r+1)
  have he (y : Y) : weight q b (height (A + L.smulRight y)) = g (A v + y) := by
    rw [height,extra _ _ v hv]
    unfold g
    split
    next h => rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    next h => rw [Submodule.finrank_sup_span_singleton h]
  simp_rw [he]
  rw [show (∑ y, g (A v + y)) = ∑ y, g y from Equiv.sum_comp (Equiv.addLeft (A v)) g]
  have hc : (univ.filter fun z => z ∈ S).card = q^r := by
    rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := ZMod q),ZMod.card]
  have he' (z : Y) : g z =
      (if z ∈ S then weight q b r - weight q b (r+1) else 0) + weight q b (r+1) := by
    unfold g; split <;> ring
  simp_rw [he']
  rw [sum_add_distrib,← sum_filter,sum_const,hc,sum_const,card_univ,
    Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,hy,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_pow]
  linarith only [cancel hq hr]

end CondensedCrown.Shell
