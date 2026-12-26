import AlgebraicLifting.HStar.Config

/-! Dual coordinates at simple vertices of a truncated chamber. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Finset
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan Filter Topology

namespace Cap

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}
    [Fintype α] [DecidableEq α] (B : Cap v o) {x : V d}

def marks (x : V d) : Finset (Option α) := by
  classical
  exact univ.filter (fun i => i ∈ active B.D.L B.h x)

omit [DecidableEq α] in
theorem mem_marks (x : V d) (i : Option α) :
    i ∈ B.marks x ↔ i ∈ active B.D.L B.h x := by
  classical
  simp [marks]

theorem dual_delta (hx : x ∈ (B.D.K B.h).extremePoints ℝ) {i : Option α}
    (hi : i ∈ active B.D.L B.h x) (j : Option α) :
    B.D.L i (B.dualRow x j) = if i = j then 1 else 0 := by
  let A := active B.D.L B.h x
  obtain ⟨y,hy⟩ := (simple B.mem hx).2 (restrictTo A (Pi.single j 1))
  have h (k) (hk : k ∈ A) : B.D.L k y = (Pi.single j 1 : Option α → ℝ) k :=
    congrFun hy ⟨k,hk⟩
  rw [dualRow,candidate_exact hx _ h,h i hi,Pi.single_apply]

theorem dual_sum (hx : x ∈ (B.D.K B.h).extremePoints ℝ) (q : U d) (y : V d) :
    q y = ∑ i ∈ B.marks x, B.D.L i y * q (B.dualRow x i) := by
  have he : y = ∑ i ∈ B.marks x, B.D.L i y • B.dualRow x i := by
    apply (simple B.mem hx).1
    funext j
    change B.D.L j y = B.D.L j (∑ i ∈ B.marks x, B.D.L i y • B.dualRow x i)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,B.dual_delta hx j.property,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq,ite_eq_left ((B.mem_marks x _).mpr j.property)]
  exact (congrArg q he).trans (by rw [map_sum]; simp only [map_smul,smul_eq_mul])

end Cap

end AlgebraicLifting.HStar
