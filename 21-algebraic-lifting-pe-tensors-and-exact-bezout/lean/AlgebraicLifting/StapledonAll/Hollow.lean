import AlgebraicLifting.StapledonAll.Normal
import AlgebraicLifting.HStarV7.Stapledon
import AlgebraicLifting.MixedVolume.VolumePlanar

/-! Classification, Pick areas and Ehrhart numerators in one coordinate chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise

open Polynomial

def chart := (LinearEquiv.finTwoArrow ℝ ℝ).symm

theorem chart_count (S : Set (ℝ × ℝ)) : Ehrhart.count (chart '' S) 1 = count S := by
  let L := (LinearEquiv.finTwoArrow ℤ ℤ).symm
  have he : MixedVolume.embedZ ⁻¹' (chart '' S) = L '' lattice S := by
    ext x
    obtain ⟨y,rfl⟩ := L.surjective x
    have hx : MixedVolume.embedZ (L y) = chart (embed y) := by
      funext i
      fin_cases i <;> rfl
    rw [Set.mem_preimage,hx,chart.injective.mem_set_image,L.injective.mem_set_image]
    rfl
  rw [HStar.count_one,Nat.card_coe_set_eq,he,Set.ncard_image_of_injective _ L.injective]
  rfl

theorem chart_hull (P : Polygon) : Ehrhart.IntegralHull (chart '' P.body) := by
  let L := (LinearEquiv.finTwoArrow ℤ ℤ).symm
  refine ⟨L '' (P.pts : Set _),P.pts.finite_toSet.image _,?_⟩
  change chart.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull,Set.image_image,Set.image_image]
  congr 1
  refine Set.image_congr (fun z _ => ?_)
  funext i
  fin_cases i <;> rfl

def numerator (P : Polygon) := HStar.hStar (chart '' P.body)

theorem hollow_numerator (P : Polygon) (hf : (interior P.body).Nonempty)
    (hi : inside P.body = 0) :
    3 ≤ boundary P.body ∧ numerator P = 1 + C ((boundary P.body : ℝ)-3)*X := by
  let Q := chart '' P.body
  have hq := chart_hull P
  have he : chart '' (interior P.body) = interior Q :=
    chart.toContinuousLinearEquiv.toHomeomorph.image_interior _
  have hf' : (interior Q).Nonempty := he ▸ hf.image chart
  have hcv : Convex ℝ Q := (convex_hull P.pts).linear_image chart.toLinearMap
  have hd : HStar.dim Q = 2 := (HStar.full_dim hcv hf').trans (Fintype.card_fin _)
  have hc : Ehrhart.count Q 1 = boundary P.body := by
    rw [show Q = _ from rfl,chart_count,P.count_partition,hi,zero_add]
  have ho : Ehrhart.count (interior Q) 1 = 0 := by rw [←he,chart_count]; exact hi
  have hn := hf'.mono interior_subset
  have h₀ := HStar.coeff_zero hq hn
  have h₁ := HStar.coeff_one hq hn
  have h₂ := (HStar.ambient hq hf').1.reflection 1 (Nat.le_add_left _ _)
  change (HStar.hStar Q).coeff 1 = (Ehrhart.count Q 1 : ℝ) - (HStar.dim Q + 1) at h₁
  change PowerSeries.coeff 1 (HStar.openSeries (interior Q) *
    (1-PowerSeries.X)^(HStar.dim Q+1)) = (HStar.hStar Q).coeff (HStar.dim Q+1-1) at h₂
  rw [hd,hc] at h₁
  simp [HStar.openSeries,PowerSeries.coeff_one_mul,hd,ho] at h₂
  have h₃ := HStar.grid_boundary_card hq hn
  change HStar.dim Q + 1 + Ehrhart.count (interior Q) 1 ≤ Ehrhart.count Q 1 at h₃
  rw [hd,hc,ho] at h₃
  refine ⟨h₃,?_⟩
  change HStar.hStar Q = _
  ext i
  rw [coeff_add,Polynomial.coeff_one,coeff_C_mul,Polynomial.coeff_X]
  have hg := HStar.degree Q
  rw [hd] at hg
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl|rfl|rfl|hi'
  · simpa using h₀
  · norm_num at h₁ ⊢
    linarith
  · simpa using h₂.symm
  rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi'),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  ring

theorem hollow_polygon_classify (P : Polygon) (hf : (interior P.body).Nonempty)
    (hi : inside P.body = 0) :
    (Unimodular P.body twoDelta.body ∧ boundary P.body = 6 ∧ volume.real P.body = 2 ∧
      numerator P = 1 + 3*X) ∨
    ∃ p q : ℕ, p ≤ q ∧ 1 ≤ q ∧ Unimodular P.body (lawrence p q) ∧
      boundary P.body = p+q+2 ∧ 2 * volume.real P.body = (p : ℝ) + q ∧
      numerator P = 1 + C ((p:ℝ)+q-1)*X := by
  obtain ⟨Q,u,h⟩ := choose_narrow P
  have hq := u.full hf
  have hiq := u.counts.1.symm.trans hi
  have hc := P.count_partition
  have ha := P.pick hf
  rw [hi,Nat.cast_zero] at ha
  obtain ⟨hmin,he⟩ := hollow_numerator P hf hi
  have counts {S : Set (ℝ × ℝ)} (hs : Unimodular P.body S) : boundary P.body = count S := by
    obtain ⟨A,rfl⟩ := hs
    rw [A.count_image,hc,hi,zero_add]
  rcases (show Q.xmin+1 = Q.xmax ∨ Q.xmin+2 ≤ Q.xmax by
    have h' := Q.horizontal_width_pos hq
    omega) with hw|hw
  · obtain ⟨p,q,hpq,w⟩ := thin hw
    have hb := (counts (u.trans w)).trans (lawrence_count p q)
    right
    refine ⟨p,q,hpq,by omega,u.trans w,hb,?_,?_⟩
    · rw [hb] at ha
      push_cast at ha
      linarith
    rw [he,hb,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
    rw [show (p:ℝ)+q+2-3 = (p:ℝ)+q-1 by ring]
  have hu := u.trans (wide hq hiq h hw)
  have hb := (counts hu).trans twoDelta_count
  left
  refine ⟨hu,hb,?_,?_⟩
  · rw [hb] at ha
    norm_num at ha
    linarith
  rw [he,hb]
  norm_num
  exact map_ofNat _ _

end AlgebraicLifting.StapledonAll
