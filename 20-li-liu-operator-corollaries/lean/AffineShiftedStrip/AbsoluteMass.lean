import AffineShiftedStrip.SharpBarriers

namespace AffineShiftedStrip
open Finset Polynomial Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

theorem textEntry (q a d m L phi : ℝ) (hq : 1 < q) (ha : a < 1/2) (hd : 0 ≤ d)
    (hl : 0 ≤ L) (hlt : L < q^m) (hp : 0 < phi)
    (M : ℕ → ℝ) (hm : ∀ n : ℕ, M n ≤ q^(n:ℝ))
    (entry : ℕ → ℝ) (B : ℝ) (he : ∀ᶠ n in atTop, entry n ≤ B) :
    Tendsto (fun n : ℕ => |entry n - strip q a d m n *
      ((q^(m+(n:ℝ))-L*M n)*q^(-(m+n)/2)/phi)|) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [he,(textUnbounded _ _ _ _ _ _ hq ha hd hl hlt hp M hm).eventually
    (eventually_ge_atTop (b+B))] with n hn ht
  exact le_trans (by linarith only [hn,ht]) (neg_le_abs _)

variable {K : Type*} [Field K] {ι τ : Type*} [Fintype ι] [Fintype τ]

def rough (W : ℕ) (C : K[X]) := ∀ P : K[X], Irreducible P → P ∣ C → W < P.natDegree

def averageWeight (h : ι → K[X]) (Λ : K[X] → ℝ) (C : K[X]) :=
  (∑ i, Λ (h i*C+1)) / Fintype.card ι

def absoluteMass (h : ι → K[X]) (C : τ → K[X]) (Λ : K[X] → ℝ) (hit : τ → Prop) :=
  (∑ j, if hit j then averageWeight h Λ (C j) else 0) / Fintype.card τ

/-- The error is charged on the original whole family. The hit condition
may depend on the entire polynomial C. -/
theorem exchangedMass [Nonempty τ] (h : ι → K[X]) (C : τ → K[X]) (Λ : K[X] → ℝ)
    (hit : τ → Prop) (hΛ : ∀ f, 0 ≤ Λ f) (main err : τ → ℝ)
    (major : ∀ j, hit j → 1 ≤ main j)
    (ap : ∀ j, hit j → main j - |err j| ≤ averageWeight h Λ (C j)) :
    ((univ.filter hit).card:ℝ)/Fintype.card τ - (∑ j, |err j|)/Fintype.card τ ≤
      absoluteMass h C Λ hit := by
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply massFloor _ main _ _ _ major
  · intro j hj
    rw [ite_eq_left hj]
    exact ap j hj
  intro j
  split
  · exact div_nonneg (sum_nonneg fun _ _ => hΛ _) (by positivity)
  exact le_rfl

theorem roughMass [Nonempty τ] (h : ι → K[X]) (C : τ → K[X]) (Λ : K[X] → ℝ)
    (W : ℕ) (hW : 0 < W) (hΛ : ∀ f, 0 ≤ Λ f) (main err : τ → ℝ)
    (major : ∀ j, rough W (C j) → 1 ≤ main j)
    (ap : ∀ j, rough W (C j) → main j - |err j| ≤ averageWeight h Λ (C j))
    (κ : ℝ) (hk : 0 < κ)
    (count : κ/W ≤ ((univ.filter (fun j => rough W (C j))).card:ℝ)/Fintype.card τ)
    (loss : (∑ j, |err j|)/Fintype.card τ ≤ κ/(2*W)) :
    0 < κ/(2*W) ∧ κ/(2*W) ≤ absoluteMass h C Λ (fun j => rough W (C j)) := by
  have H := exchangedMass h C Λ (fun j => rough W (C j)) hΛ main err major ap
  have e : κ/W = 2*(κ/(2*W)) := by ring
  exact ⟨by positivity,by linarith only [count,loss,H,e]⟩

theorem pairedMass [Nonempty τ] (h : ι → K[X]) (C : τ → K[X]) (Λ : K[X] → ℝ)
    (hit : τ → Prop) (hΛ : ∀ f, 0 ≤ Λ f) (main err : τ → ℝ)
    (major : ∀ j, hit j → 1 ≤ main j)
    (ap : ∀ j, hit j → main j - |err j| ≤ averageWeight h Λ (C j))
    (n θ c V diag : ℝ) (hn : 1 ≤ n) (hc : 0 ≤ c) (hv : c * Real.log n ≤ V)
    (hd : diag ≤ (c*Real.log n)^2 / 2)
    (pairs : (V^2 - diag)/n^θ ≤ 2 * (((univ.filter hit).card:ℝ)/Fintype.card τ))
    (loss : (∑ j, |err j|)/Fintype.card τ ≤ (c*Real.log n)^2/(8*n^θ)) :
    (c*Real.log n)^2/(8*n^θ) ≤ absoluteMass h C Λ hit :=
  twoPrimeFloor V _ _ diag _ _ _ (Real.rpow_pos_of_pos (by linarith) θ)
    (mul_nonneg hc (Real.log_nonneg hn)) hv hd pairs
    (exchangedMass h C Λ hit hΛ main err major ap) loss

theorem polynomialSign (a b z : K[X]) (hab : a ≠ b) (hz : z ≠ 0) :
    ∃ ξ : K[X] → ℝ, (∀ m, |ξ m| = 1) ∧ ξ (a*z) = 1 ∧ ξ (b*z) = -1 ∧
      ¬∃ γ : K[X] → ℝ, ∀ p, ξ (p*z) = γ z := by
  let ξ := fun m => if m = a*z then (1:ℝ) else -1
  have ha : ξ (a*z) = 1 := by simp [ξ]
  have ne : b*z ≠ a*z := fun e => hab (mul_right_cancel₀ hz e.symm)
  have hb : ξ (b*z) = -1 := by simp [ξ,ne]
  refine ⟨ξ,fun m => by unfold ξ; split <;> norm_num,ha,hb,?_⟩
  rintro ⟨γ,hγ⟩
  linarith [hγ a,hγ b]

end
end AffineShiftedStrip
