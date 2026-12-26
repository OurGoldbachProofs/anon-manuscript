import CondensedCrown.CrownSplit

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y]

variable (h : Large q) (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = b-d)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (P : Family q Y) (w : ℕ → ℝ)

include h hl hd

theorem short_table (hc : c ≤ b-d) {u : ℕ} (hu : u ≤ c) :
    Priced q (fun i j => (((q^s:ℕ):ℝ)^2)⁻¹ *
      ∑ t, full ((B i-B j).prod ((P u t).comp (C i-C j)))) (2*(s:ℝ)+(f l (d+c)+3)) := by
  have hpu : finrank (ZMod q) (X × (Fin u → ZMod q)) = d+u := by
    simp [Module.finrank_prod,hd]
  let M (t : Fin ((q^s)^2)) (i : ι) := (B i).prod ((P u t).comp (C i))
  have hp : 0 < q := by have := h.field; omega
  have hn : 0 < (Fintype.card (Fin ((q^s)^2)):ℝ) := by rw [Fintype.card_fin]; positivity
  have he : (Fintype.card (Fin ((q^s)^2)):ℝ) ≤ (q:ℝ)^(2*(s:ℝ)) := by
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,mul_comm,Real.rpow_mul (by positivity),
      Real.rpow_two,Real.rpow_natCast]
  have hh := Priced.avg h.one (fun t i j => full (M t i - M t j)) hn he
    (fun t => (basic h hl hpu (by have := params.2.1; omega) (M t)).mono h.one
      (add_le_add_left (f_mono l (Nat.add_le_add_left hu d)) _))
  have eq (t i j) : M t i - M t j = (B i-B j).prod ((P u t).comp (C i-C j)) := by
    ext x <;> simp [M]
  simp_rw [eq,Fintype.card_fin,Nat.cast_pow (q^s) 2] at hh
  exact hh

theorem common_table (hc : c ≤ b-d) (hw : ∀ u, |w u| ≤ 3^(n+1))
    (ht : 2*(s:ℝ)+f l (d+c) ≤ budget l) :
    Priced q (fun i j => mix P w (B i-B j) (C i-C j)) (budget l + 6) := by
  have hn : (Icc a c).card ≤ q := by
    rw [Nat.card_Icc]
    have := params.2.2.2
    have := h.dims
    omega
  unfold mix
  refine (Priced.rangeSum (t := budget l + 4) h.one _ _ hn ?_).mono h.one (by linarith)
  intro u hu
  have ha : |w u| ≤ (q:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    exact (hw u).trans ((le_add_of_nonneg_right zero_le_one).trans h.coef)
  exact ((short_table h hl hd B C P hc (mem_Icc.mp hu).2).scale h.one (w u) ha).mono
    h.one (by linarith only [ht])

end CondensedCrown.Crown
