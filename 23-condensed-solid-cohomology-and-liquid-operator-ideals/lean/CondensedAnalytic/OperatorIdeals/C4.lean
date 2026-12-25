import CondensedAnalytic.OperatorIdeals.C4Order
import CondensedAnalytic.OperatorIdeals.C4CollDraw
import CondensedAnalytic.OperatorIdeals.C4CollCost
import CondensedAnalytic.OperatorIdeals.C4Pencil
import CondensedAnalytic.OperatorIdeals.C4GeomGap
import CondensedAnalytic.OperatorIdeals.C4GeomCost

/-! A nine-dimensional quadric improves the exponent to 29/18. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further

theorem finite9 {p L : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hl : p^36 * 3^64 < 2^L) :
    C3.HalfCost (C3.eye (ι := Parameter p)) (fee L*(p:ℝ)^29) := by
  have hp' : 3 ≤ p := by omega
  obtain ⟨B,hs,hb⟩ := standard9 p
  have hd : finrank (ZMod p) (Fin 9 → ZMod p) = 9 := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨R,hR⟩ := C3.choose_lines B
  obtain ⟨A,S,hA,hS,he⟩ := draw hp hs hb hd R hR.valid hR.unique
  have hn : Fintype.card (Parameter p) = p^18 := by simp [Parameter,ZMod.card]
  let s := slices hR hs hb hd
  obtain ⟨D,hD,h₁,h₂⟩ := gap hp' hn hs hb hd hR s A hA S he
  have h₀ : C3.HalfCost (M0 s A) (65600*(p:ℝ)^29) := by
    refine hyper_budget hp' hn hs hb hd hR s A hA fun x => ?_
    let f (i) := (B (A i x.val)).domRestrict (s x).T
    exact cone_cost hp' (hs.restrict _) (s x).nondeg (s x).rank f
  exact (main_cost hp' hn hl S hS (M0 s A) D h₀ hD h₁ h₂).mono (le_of_eq (by unfold fee; ring))

theorem binary9 {p k : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (hk : p ≤ 2^k) :
    C3.N (p^18) ≤ 1000000*(k:ℝ)*(p:ℝ)^29 := by
  obtain ⟨h₁,h₂⟩ := fit hp hk
  exact (C3.N_upper (by simp [Parameter,ZMod.card]) (finite9 hp h₁)).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem above9 {r : ℝ} (hr : (29:ℝ)/18 < r) :
    ∃ n : ℕ, 2 ≤ n ∧ C3.N n < (n:ℝ)^r := by
  obtain ⟨p,k,hp,h₁,hk,h₂⟩ := prime_size hr
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p^18,(show 2 ≤ p by omega).trans (Nat.le_self_pow (by decide) p),?_⟩
  rw [Nat.cast_pow]
  exact (binary9 h₁ hk).trans_lt h₂

theorem range9 :
    (3:ℝ)/2 ≤ C3.exponent ∧ C3.exponent ≤ (29:ℝ)/18 ∧
    C3.exponent < (1+Real.sqrt 5)/2 := by
  refine ⟨C3.new_range.1,?_,C3.new_range.2.2⟩
  have hlow : ∀ x ∈ C3.orders, (3:ℝ)/2 ≤ x := by
    rintro _ ⟨n,hn,rfl⟩
    exact C3.order_lower hn
  apply le_of_forall_gt
  intro r hr
  obtain ⟨n,hn,h⟩ := above9 hr
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hx : 0 < C3.N n := lt_of_lt_of_le (by positivity) (C3.pointwise_lower hn)
  have hmem : Real.logb n (C3.N n) ∈ C3.orders := ⟨n,hn,rfl⟩
  exact (csInf_le ⟨_,hlow⟩ hmem).trans_lt ((Real.logb_lt_iff_lt_rpow hn' hx).mpr h)

end CondensedAnalytic.OperatorIdeals.Further
