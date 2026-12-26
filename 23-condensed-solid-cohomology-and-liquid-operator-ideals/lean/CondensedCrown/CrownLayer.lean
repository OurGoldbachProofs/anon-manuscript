import CondensedCrown.CrownPiece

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
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

variable (h : Large q) (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = b-d)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (P : Family q Y) (w : ℕ → ℝ)

include h hl hd hy

lemma pieces (ht : Joint.tensorConstant ≤ q) (hw : Fits P w U) (hn : l ≤ n)
    (hr : ∀ j, j ≤ l → l-j ≤ d → admissible j (remaining l j)) :
    Priced q (fun i z => ∑ j ∈ range (l+1), ∑ V : Spaces q U j,
      piece P w j V (B i-B z) (C i-C z)) (budget l + 13) := by
  refine (Priced.rangeSum (t := budget l + 11) h.one _ _
    (by rw [card_range]; exact (Nat.add_le_add_right hn 1).trans h.dims) ?_).mono h.one (by linarith)
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc := subspace_count h.primeSize hl hj'
  rw [Nat.card_eq_fintype_card] at hc
  have hu : (Fintype.card (Spaces q U j):ℝ) ≤ (q:ℝ)^(1+((j*(l-j):ℕ):ℝ)) := by
    rw [Real.rpow_add (by have := h.one; linarith : 0 < (q:ℝ)),Real.rpow_one,Real.rpow_natCast]
    exact_mod_cast hc.trans (Nat.mul_le_mul_right _ ((by decide : 2 ≤ 3).trans h.primeSize))
  refine (Priced.sum h.one (fun V i z => piece P w j V (B i-B z) (C i-C z))
    hu (kernel_piece h hl hd hy B C P w ht hw hj' hn (hr _ hj'))).mono h.one ?_
  rw [Nat.cast_mul]
  linarith

theorem two_blocks (ht : Joint.tensorConstant ≤ q)
    (htab : Joint.Contract q Y a c n (b-d) (q^s)) (hn : l ≤ n) :
    Priced q (fun i j => full ((B i-B j).prod (C i-C j))) (budget l + 14) := by
  rcases cases_budget hn with hle | ⟨_,hc,hp,hr⟩
  · have he : finrank (ZMod q) (X × Y) = b := by
      rw [Module.finrank_prod,hd,hy,Nat.add_sub_of_le params.2.1]
    have ha := basic h hl he le_rfl (fun i => (B i).prod (C i))
    have hh (i j) : (B i).prod (C i) - (B j).prod (C j) = (B i-B j).prod (C i-C j) := rfl
    simp_rw [hh] at ha
    exact ha.mono h.one (by linarith only [hle])
  obtain ⟨G,v,hv,hg⟩ := get_tables (U := U) h htab
  have ha : ∀ j, j ≤ l → l-j ≤ d → admissible j (remaining l j) := by
    intro j hj hj'
    obtain ⟨hx,hz⟩ := hr j hj hj'
    unfold admissible remaining
    exact ⟨by linarith only [hx],fun H => by linarith only [hz H]⟩
  simp_rw [exact_split hl G v]
  exact (((common_table h hl hd B C G v hc hv hp).mono h.one (by
    linarith : budget l + 6 ≤ budget l + 13)).plus
      (pieces h hl hd hy B C G v ht hg hn ha) h.big).mono h.one (by linarith)

end CondensedCrown.Crown
