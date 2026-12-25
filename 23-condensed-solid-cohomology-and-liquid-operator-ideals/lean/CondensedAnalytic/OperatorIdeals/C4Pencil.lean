import CondensedAnalytic.OperatorIdeals.C4CollHyper
import CondensedAnalytic.OperatorIdeals.C4Correction

/-! The total cost after concentrating all the plane tests on a hyperplane. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}
    {ι : Type} [Fintype E] [DecidableEq E]

theorem concentrate (hp : 3 ≤ p) (hs : B.IsSymm) (l : Lines B R)
    (s : ∀ x : ↥R, Slice B x.val) (A : ι → E →ₗ[ZMod p] E)
    (ha : ∀ i u v, B (A i u) v = -B (A i v) u) (H : E →ₗ[ZMod p] ZMod p) :
    M0 s A = fun i j => (R.card:ℝ)⁻¹ *
      ∑ x ∈ univ.filter (fun x : ↥R => H x.val = 0), piece H s A x i j := by
  funext i j
  have hc (x : ↥R) : (cone (B.restrict (s x).T)).card = p^6-1 := by
    simpa only [Fintype.card_coe] using (s x).cone_card hp hs
  simp only [M0,hc,← mul_sum]
  congr 1
  change ((p^6-1:ℕ):ℝ)⁻¹ * (∑ x : ↥R, ∑ y ∈ cone (B.restrict (s x).T),
    marks B (A i) (A j) x.val y.val) = _
  rw [weighted_flags hp hs l s (A i) (A j) (ha i) (ha j) H,mul_sum]
  symm
  apply sum_subset (filter_subset ..)
  intro x hx h
  have hz : H x.val ≠ 0 := fun he => h (mem_filter.mpr ⟨hx,he⟩)
  simp [piece,discount,hz]

theorem hyper_budget [Fintype ι] (hp : 3 ≤ p) (hn : Fintype.card ι = p^18)
    (hs : B.IsSymm) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9) (l : Lines B R)
    (s : ∀ x : ↥R, Slice B x.val) (A : ι → E →ₗ[ZMod p] E)
    (ha : ∀ i u v, B (A i u) v = -B (A i v) u)
    (hm : ∀ x, HalfCost (localMean s A x) (1000*(Fintype.card ι:ℝ)*p^5)) :
    HalfCost (M0 s A) (65600*(p:ℝ)^29) := by
  obtain ⟨H,hx,hy⟩ := hyper hp hs hb hd l s
  have hr := (line_bounds l hp (odd_zeros (m := 4) hp hs hb hd)).1
  rw [Fintype.card_coe] at hr
  let T := univ.filter fun x : ↥R => H x.val = 0
  have ht (x) (he : x ∈ T) : HalfCost (piece H s A x) (4100*(Fintype.card ι:ℝ)*p^6) :=
    piece_bound hp hs H s A x (mem_filter.mp he).2 (hy x (mem_filter.mp he).2) (hm x)
  rw [concentrate hp hs l s A ha H]
  refine ((sum_cost T _ (by positivity) ht).scale (R.card:ℝ)⁻¹).mono ?_
  have h₁ : (p:ℝ)^7 ≤ R.card := by exact_mod_cast hr
  have h₂ : (T.card:ℝ) ≤ 4*(p:ℝ)^6 := by exact_mod_cast hx
  have h₃ : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ ((by positivity : 0 < (p:ℝ)^7).trans_le h₁),
    hn,Nat.cast_pow]
  calc
    _ ≤ (4*(p:ℝ)^6)^2 * (4100*(p:ℝ)^18*p^6) := by gcongr
    _ = (p:ℝ)^7 * (65600*(p:ℝ)^29) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

end CondensedAnalytic.OperatorIdeals.Further
