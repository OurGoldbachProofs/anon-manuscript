import AlgebraicLifting.GTheorem.Roof

/-! The numerical necessity inequalities, with no Lefschetz hypothesis on the real volume form. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
open Module PolytopeEuler PolytopeEuler.Star HStar LogConcave.Fan

variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ}
variable {B : TopFan s o} {q : U d}

theorem strong_generic (c : Context s o) (g : Direction B q) (k : ℕ) (hk : 2*k ≤ d) :
    Function.Injective (powerMap (roof_shell c g) (valid c B) k (d-2*k)) := by
  let _ := IsFractionRing.charP (Coord (Fin d) (Row s)) 2
  exact generic_lefschetz (roof_shell c g) (size_roof c) (valid c B)
    (top_roof c (valid c B)) generic_diff _ _ (by rw [Fintype.card_fin]; omega)

theorem g_quotient (c : Context s o) (hq : Direction B q) (k : ℕ) (hk : 2*k+1 ≤ d) :
    g s (k+1) =
      (finrank (Func (Fin d) (Row s))
        (grade (facets B) (opens B q) (params (coeffs s)) (k+1) ⧸
          LinearMap.range (powerMap (roof_shell c hq) (valid c B) k 1)) : ℤ) := by
  let _ := IsFractionRing.charP (Coord (Fin d) (Row s)) 2
  have h := quotient_dimension (roof_shell c hq) (size_roof c) (valid c B)
    (top_roof c (valid c B)) generic_diff k (by rw [Fintype.card_fin]; omega)
  rw [g_pos_index (by omega),Nat.add_sub_cancel,step_count c hq,step_count c hq,h,Nat.cast_add]
  exact add_sub_cancel_left _ _

/-- This includes the injection into the upper middle layer in odd dimension. -/
theorem increasing (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    {k : ℕ} (hk : 2*k+1 ≤ d) : h s k ≤ h s (k+1) := by
  obtain ⟨o,ho⟩ := hi
  have c : Context s o := ⟨hc,ho,by omega⟩
  obtain ⟨B⟩ := c.exists_cap
  obtain ⟨q,_,hq,_⟩ := directions c B
  have h₀ := g_quotient c hq k hk
  rw [g_pos_index (by omega),Nat.add_sub_cancel] at h₀
  exact sub_nonneg.mp (h₀.symm ▸ Nat.cast_nonneg _)

theorem stanley_necessity (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) :
    (∀ k < d/2, h s k ≤ h s (k+1)) ∧ ∀ k ≤ d/2, 0 ≤ g s k := by
  refine ⟨fun k hk => increasing hc hi (by omega),?_⟩
  rintro (_|k) hk
  · rw [g_zero]; exact zero_le_one
  rw [g_pos_index (by omega),Nat.add_sub_cancel]
  exact sub_nonneg.mpr (increasing hc hi (by omega))

theorem g_two_bound (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hd : 4 ≤ d) :
    0 ≤ g s 2 ∧ g s 2 ≤ ((g s 1).toNat + 1).choose 2 ∧
    (g s 2 = ((g s 1).toNat + 1).choose 2 ↔ PolytopeEuler.layer s 1 = s.powersetCard 2) := by
  have hm : dim s = d := by rw [dim_full hi,finrank_pi,Fintype.card_fin]
  have hg : 0 ≤ g s 1 := (stanley_necessity hc hi).2 1 (by omega)
  have he := twice_choose ((g s 1).toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hg] at he
  obtain ⟨ha,hb⟩ := g_growth hc (nonempty_of_full hi) (by omega)
  refine ⟨g_two hc hi hd,by linarith only [he,ha],?_⟩
  rw [← hb]
  constructor <;> intro h <;> linarith only [h,he]

theorem simple_necessity {n : ℕ} {A : Finset (Fin (n+1) → ℝ)}
    (hc : Simple A) (hi : (interior (convexHull ℝ (A : Set (Fin (n+1) → ℝ)))).Nonempty)
    {k : ℕ} (hk : k < (n+1)/2) : dualNumber A k ≤ dualNumber A (k+1) := by
  obtain ⟨t,ht,hit,e⟩ := dual_realization hc hi
  rw [dualNumber,dualNumber,e]
  exact increasing ht hit (by omega)

end AlgebraicLifting.GTheorem
