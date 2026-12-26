import AlgebraicLifting.LogConcave.GridLimit

/-! Pass the index inequality to all compact convex bodies at once.
Every occurrence of a repeated argument uses the same approximant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

namespace Grid

theorem cons_approx {m : ℕ} {F : Fin m → Shape n} {A : ℕ → Fin m → Shape n}
    {P : Shape n} {B : ℕ → Shape n}
    (ha : ∀ i, Approx (F i) (fun N => A N i)) (hb : Approx P B) :
    ∀ i, Approx ((Fin.cons P F : Fin (m+1) → Shape n) i)
      (fun N => (Fin.cons (B N) (A N) : Fin (m+1) → Shape n) i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hb
  | succ j => simpa only [Fin.cons_succ] using ha j

theorem slots_limit {F : Fin n → Shape (n+2)} {A : ℕ → Fin n → Shape (n+2)}
    {P Q : Shape (n+2)} {B C : ℕ → Shape (n+2)}
    (ha : ∀ i, Approx (F i) (fun N => A N i)) (hb : Approx P B) (hc : Approx Q C) :
    Tendsto (fun N : ℕ => slots (A N) (B N) (C N) / (N : ℝ)^(n+2))
      atTop (𝓝 (slots F P Q)) :=
  mixed_limit (A := fun N => Fin.cons (B N) (Fin.cons (C N) (A N)))
    (cons_approx (cons_approx ha hc) hb)

theorem scale_inequality {u x y v a b : ℝ} (h : u * (x+y-2*v) ≤ (a-b)^2) (r : ℝ) :
    u/r * (x/r+y/r-2*(v/r)) ≤ (a/r-b/r)^2 := by
  rw [← add_div,← mul_div_assoc,← sub_div,← sub_div,div_mul_div_comm,div_pow,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end Grid

open Grid

theorem grid_extension (hh : ∀ (F : Fin n → Shape (n+2)), (∀ j, FinitePoly (F j)) →
    IndexOne {P | FinitePoly P} (slots F)) : Alexandrov n := by
  intro F hF U hU X hX Y hY
  choose B hB using fun j => approximate (hF j)
  let A := fun N j => B j N
  have ha (i) : Approx (F i) (fun N => A N i) := hB i
  obtain ⟨u,hu⟩ := approximate hU
  obtain ⟨x,hx⟩ := approximate hX
  obtain ⟨y,hy⟩ := approximate hY
  have hleft := (slots_limit ha hu hu).mul
    (((slots_limit ha hx hx).add (slots_limit ha hy hy)).sub
      ((slots_limit ha hx hy).const_mul 2))
  have hright := ((slots_limit ha hu hx).sub (slots_limit ha hu hy)).pow 2
  refine le_of_tendsto_of_tendsto' hleft hright ?_
  intro N
  have h := hh (A N) (fun j => ((ha j).2 N).1) (u N) (hu.2 N).1
    (x N) (hx.2 N).1 (y N) (hy.2 N).1
  exact scale_inequality h _

end AlgebraicLifting.LogConcave
