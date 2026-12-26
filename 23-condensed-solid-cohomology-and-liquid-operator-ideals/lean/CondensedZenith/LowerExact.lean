import CondensedZenith.LowerMinimum

/-! Attainment of the actual operator price by four real rank-one terms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedApex.Half
open CondensedDeep Finset
open scoped ENNReal

def productMap := (rightMap indices pattern rad).comp (leftMap indices rad)

lemma readEntry (i j : I) : entry indices indices (i,j) productMap = Z i j := by
  change rightMap indices pattern rad (leftMap indices rad (axis (indices i))) (indices j) = _
  rw [rightMap,weighted_eval,row_eval,sum_eq_single i]
  · rw [leftMap,weighted_eval]
    change pattern i j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices i)
      * rad i ^ 2) * rad j ^ 2 = wt i * H i j * wt j
    rw [lp.single_apply_self,one_mul,pattern,mul_comm (H i j)]
    rfl
  · intro k _ h
    rw [leftMap,weighted_eval]
    change pattern k j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices k)
      * rad k ^ 2) = 0
    rw [lp.single_apply_ne _ _ _ (fun e => h (indices.injective e)),zero_mul,mul_zero]
  simp

lemma pricedProduct : (prices productMap (1/3)).Nonempty := by
  have hx := priced indices (fun i => (radPos i).le) input input_norm
  have hy := priced indices (fun i => (radPos i).le) output output_norm
  exact output_nonempty (bounded_inf hx).1 (bounded_inf hy).1

lemma capture {z : ℝ} (h : z ∈ prices productMap (1/3)) :
    ∃ s, Rep Z s s ∧ z = s^3 := by
  obtain ⟨φ,y,hφ,hy,rfl⟩ := h
  let r (j : ℕ) := root (size φ y j)
  have hr : Summable r := hy
  have hn (j : ℕ) : 0 ≤ r j := root_nn (size_nn ..)
  refine ⟨∑' j, r j,⟨fun j i => φ j (axis (indices i)),fun j i => y j (indices i),r,
    ?_,hr.hasSum,hn,fun j => hr.le_tsum j (fun i _ => hn i),?_⟩,?_⟩
  · intro i j
    rw [← readEntry]
    exact hφ.mapL (entry indices indices (i,j))
  · intro j
    have he := cost_entry indices indices φ y j
    rw [Fintype.sum_prod_type] at he
    unfold r
    rw [root_cube (size_nn ..)]
    exact he
  change (∑' j, r j)^(((1:ℝ)/3)⁻¹) = _
  rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

lemma minSeries {x y : Family} (hu : claim x y ≤ ceiling)
    (hm : ∀ u v, frame u v → claim x y ≤ claim u v)
    {s b : ℝ} (h : Rep Z s b) : claim x y ≤ s := by
  rcases le_total s capRoot with hk|hk
  · obtain ⟨u,v,hf,_,_,hc⟩ := problem h hk
    exact (hm _ _ hf).trans hc
  exact hu.trans ((by norm_num [ceiling,capRoot] : ceiling ≤ capRoot).trans hk)

/-- The countable operator problem attains the price of a minimizing real
four-term decomposition, with no sign or basis restrictions. -/
theorem priceAttained :
    ∃ x y : Family, frame x y ∧ claim x y ≤ ceiling ∧
      nu productMap (1/3) = claim x y ^ 3 ∧
      ∀ s b, Rep Z s b → claim x y ≤ s := by
  obtain ⟨x,y,hxy,hu,hm⟩ := minimum
  refine ⟨x,y,hxy,hu,le_antisymm (upperPrice hxy) (le_csInf pricedProduct ?_),
    fun _ _ h => minSeries hu hm h⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := capture hz
  exact (Odd.strictMono_pow (by decide : Odd 3)).monotone (minSeries hu hm hs)

theorem ratioWindow {tree : Tree} (h : approved tree) :
    103403125/10^8 < quotient indices pattern rad rad ∧
    quotient indices pattern rad rad < 103403126/10^8 := by
  have hl : floorPrice ^ 3 ≤ nu productMap (1/3) := by
    refine le_csInf pricedProduct ?_
    intro z hz
    obtain ⟨s,hs,rfl⟩ := capture hz
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone (seriesFromTree h hs)
  refine ⟨?_,upperWindow⟩
  have hr (i : I) := (radPos i).le
  rw [quotient,left_exact indices hr,right_exact indices gram.size_pos hr gram.norm gram.row gram.column]
  apply (lt_div_iff₀ (by norm_num [Fin.sum_univ_four,rad])).mpr
  exact lt_of_lt_of_le (by norm_num [Fin.sum_univ_four,rad,floorPrice]) hl

end CondensedZenith.Anisotropic
