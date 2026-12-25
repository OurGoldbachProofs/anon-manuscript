import CondensedAnalytic.LiquidTheory.ApproxNumbers

/-! Rank-one expansions in operator norm. Bounds are imposed on the
invariant products of the vector and functional norms. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
  {a C b γ p : ℝ}

def Expansion (T : E →L[ℝ] F) (P : (ℕ → ℝ) → Prop) : Prop :=
  ∃ (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F), HasSum (atoms φ y) T ∧ P (size φ y)

abbrev GasExpansion (T : E →L[ℝ] F) := Expansion T Gas

abbrev LiquidExpansion (T : E →L[ℝ] F) (a : ℝ) := Expansion T (fun x => Liquid x a)

abbrev partialSum (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ) :=
  ∑ i ∈ s, atoms φ y i

def eraseOn {M : Type} [Zero M] (s : Finset ℕ) (y : ℕ → M) (i : ℕ) :=
  if i ∈ s then 0 else y i

omit [NormedSpace ℝ F] in
lemma erase_size (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ) :
    size φ (eraseOn s y) = rest (size φ y) s := by
  ext i
  by_cases hi : i ∈ s <;> simp [size,eraseOn,rest,hi]

lemma erase_sum (h : HasSum (atoms φ y) T) (s : Finset ℕ) :
    HasSum (atoms φ (eraseOn s y)) (T - partialSum φ y s) := by
  let f := fun i => if i ∈ s then atoms φ y i else 0
  have hf : HasSum f (partialSum φ y s) := by
    have hw : ∑ i ∈ s, f i = partialSum φ y s :=
      sum_congr rfl fun i hi => ite_eq_left hi
    rw [← hw]
    exact hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
  refine (h.sub hf).congr_fun fun i => ?_
  by_cases hi : i ∈ s <;> simp [eraseOn,atoms,f,hi]

omit [NormedSpace ℝ F] in
lemma rest_sum (h : Summable (size φ y)) (s : Finset ℕ) :
    Summable (rest (size φ y) s) := by
  refine Summable.of_nonneg_of_le (rest_nonneg (size_nn _ _) _) (fun i => ?_) h
  unfold rest
  split
  · exact size_nn _ _ _
  · exact le_rfl

theorem error_le (h : HasSum (atoms φ y) T) (k : Summable (size φ y)) (s : Finset ℕ) :
    ‖T - partialSum φ y s‖ ≤ ∑' i, rest (size φ y) s i :=
  (erase_sum h s).norm_le_of_bounded (rest_sum k s).hasSum fun i => by
    rw [atom_norm,erase_size]

theorem an_tail (h : HasSum (atoms φ y) T) {q : ℕ → ℝ}
    (hd : Dominated (size φ y) q) (hq : Summable q) (hn : ∀ i, 0 ≤ q i) (n : ℕ) :
    an T n ≤ ∑' j, q (j+n) := by
  obtain ⟨s,hs,he⟩ := best_tail hd (size_nn _ _) hq hn n
  exact (an_le T ((low_sum φ y s).mono hs)).trans
    ((error_le h (summable_transfer hd (size_nn _ _) hq hn).1 s).trans he)

theorem gas_to_approx (h : HasSum (atoms φ y) T)
    (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (hd : Dominated (size φ y) (stretch C b γ)) (n : ℕ) :
    an T n ≤ stretch (∑' j, stretch C (b/2) γ j) (b/2) γ n := by
  apply (an_tail h hd (stretch_summable hc hb hg) (stretch_nonneg hc _ _) n).trans
  simpa only [stretch,one_mul,mul_comm] using stretch_tail hc hb hg n

theorem gas_an (h : GasExpansion T) : Gas (an T) := by
  obtain ⟨φ,y,hs,C,b,γ,hc,hb,hg,hd⟩ := h
  exact ⟨_,_,_,tsum_nonneg (stretch_nonneg hc _ _),half_pos hb,hg,
    (dominated_nat_iff (an_anti _)).mpr (gas_to_approx hs hc hb hg hd)⟩

end CondensedAnalytic.LiquidTheory.Approx
