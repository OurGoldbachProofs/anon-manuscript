import AlgebraicLifting.OddTensor.Count

noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix Finset

variable {A K : Type} [Field K] {d : ℕ}

/-- Transport of a first-slot identity along the orbit of the first position. -/
def SlotSymmetry (T : (Fin (d+1) → A) → K) : Prop :=
  ∀ j : Fin (d+1), ∃ u : Equiv.Perm (Fin (d+1)), u 0 = j ∧ ∀ a, T (a ∘ u) = T a

theorem slotFormula {T : (Fin (d+1) → A) → K} (h : SlotSymmetry T)
    {ι : Type} [Fintype ι] (v : ι → A) (x : A) (c : ι → K)
    (hc : ∀ b, T (Fin.cons x b) = ∑ i, c i * T (Fin.cons (v i) b))
    (a : Fin (d+1) → A) (j : Fin (d+1)) (hj : a j = x) :
    T a = ∑ i, c i * T (Function.update a j (v i)) := by
  obtain ⟨u,hu,he⟩ := h j
  have eq (z : A) : Function.update a j z ∘ u = Fin.cons z (Fin.tail (a ∘ u)) := by
    rw [← hu, Function.update_comp_eq_of_injective a u.injective]
    funext k
    cases k using Fin.cases <;> simp [Fin.tail]
  have hh : Fin.cons x (Fin.tail (a ∘ u)) = a ∘ u := by
    rw [← hj, ← hu]; exact Fin.cons_self_tail (a ∘ u)
  calc
    T a = T (Fin.cons x (Fin.tail (a ∘ u))) := by rw [hh, he]
    _ = _ := by
      rw [hc]
      exact sum_congr rfl fun i _ => by rw [← eq, he]

variable [Fintype A]

theorem pureOfRankOne (T : (Fin (d+1) → A) → K)
    (h : ∀ j : Fin (d+1), ∃ u : Equiv.Perm (Fin (d+1)), u 0 = j ∧ ∀ a, T (a ∘ u) = T a)
    (hr : (flat T).rank ≤ 1) (i : A) (hi : T (fun _ => i) ≠ 0) :
    ∃ v : A → K, ∀ a, T a = T (fun _ => i) * ∏ j, v (a j) := by
  let c := T (fun _ => i)
  let v (x : A) := T (Fin.cons x (fun _ => i)) / c
  have hconst : Fin.cons (α := fun _ => A) i (fun _ : Fin d => i) = fun _ => i := by
    funext j
    cases j using Fin.cases <;> simp
  have hm (x : A) (b : Fin d → A) : T (Fin.cons x b) = v x * T (Fin.cons i b) := by
    let M := (flat T).submatrix ![x,i] ![b,fun _ => i]
    have hz : M.det = 0 := by
      by_contra hn
      have hh : M.rank ≤ 1 := (rank_submatrix_le _ _ _).trans hr
      rw [M.rank_of_isUnit (by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hn)] at hh
      simp at hh
    rw [det_fin_two] at hz
    change T (Fin.cons x b) * T (Fin.cons i (fun _ => i)) -
      T (Fin.cons x (fun _ => i)) * T (Fin.cons i b) = 0 at hz
    rw [hconst] at hz
    unfold v c
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact sub_eq_zero.mp hz
  have hs (a : Fin (d+1) → A) (j : Fin (d+1)) :
      T a = v (a j) * T (Function.update a j i) := by
    simpa using slotFormula (T := T) h (fun _ : Unit => i) (a j) (fun _ => v (a j))
      (by intro b; simpa using hm (a j) b) a j rfl
  have hp (s : Finset (Fin (d+1))) (a : Fin (d+1) → A) (ha : ∀ j ∉ s, a j = i) :
      T a = c * ∏ j ∈ s, v (a j) := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      rw [show a = fun _ => i from funext fun j => ha j (by simp)]
      simp [c]
    | @insert j s hj ih =>
      rw [hs a j, ih (Function.update a j i) (by
        intro l hl
        by_cases e : l = j
        · simp [e]
        · rw [Function.update_of_ne e, ha l (by simp [e,hl])]), prod_insert hj]
      have hprod : (∏ l ∈ s, v (Function.update a j i l)) = ∏ l ∈ s, v (a l) :=
        prod_congr rfl fun l hl => by rw [Function.update_of_ne (show l ≠ j by grind)]
      rw [hprod]
      ring
  exact ⟨v, fun a => hp univ a (by simp)⟩

end AlgebraicLifting.OddTensor
