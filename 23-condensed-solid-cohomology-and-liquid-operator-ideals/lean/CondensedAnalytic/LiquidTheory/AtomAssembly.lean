import CondensedAnalytic.LiquidTheory.DyadicExpansions

/-! Absolute summation permits flattening the dyadic rows. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
  {a C b γ p : ℝ}
variable {q r : ℕ → ℝ}

def flatten {M : Type} (f : ℕ → ℕ → M) (k : ℕ) := f (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2

@[simp] lemma flatten_pair {M : Type} (f : ℕ → ℕ → M) (p : ℕ × ℕ) :
    flatten f (Nat.pairEquiv p) = f p.1 p.2 := by simp only [flatten,Equiv.symm_apply_apply]

omit [NormedSpace ℝ F] in
lemma size_flat {f : ℕ → ℕ → E →L[ℝ] ℝ} {v : ℕ → ℕ → F}
    (h : Dominated (fun p : ℕ × ℕ => size (f p.1) (v p.1) p.2) r) :
    Dominated (size (flatten f) (flatten v)) r := by
  apply (Dominated.exchange Nat.pairEquiv).mp
  simpa only [size, flatten_pair] using h

lemma assemble_rows {f : ℕ → ℕ → E →L[ℝ] ℝ} {v : ℕ → ℕ → F}
    {A : ℕ → E →L[ℝ] F} (h₀ : A 0 = 0) (hA : Tendsto A atTop (𝓝 T))
    (hd : ∀ j, HasSum (atoms (f j) (v j)) (A (j+1) - A j))
    [CompleteSpace F] (hs : Summable (size (flatten f) (flatten v))) :
    HasSum (atoms (flatten f) (flatten v)) T := by
  let G := atoms (flatten f) (flatten v)
  have hg : Summable G := hs.of_norm_bounded fun i => (atom_norm _ _ _).le
  have hh : HasSum (fun j => A (j+1) - A j) (∑' i, G i) := by
    apply (Nat.pairEquiv.hasSum_iff.mpr hg.hasSum).prod_fiberwise
    intro j
    apply (hd j).congr_fun
    intro i
    simp only [G,atoms,Function.comp_apply,flatten_pair]
  have he : (∑' i, G i) = T := by
    apply tendsto_nhds_unique hh.tendsto_sum_nat
    simp only [sum_range_sub, h₀, sub_zero]
    exact hA
  exact hg.hasSum_iff.mpr he

theorem expansion_of_an [CompleteSpace F] (hq : Antitone q) (hp : ∀ j, 0 < q j)
    (ht : Tendsto q atTop (𝓝 0)) (h : ∀ j, an T j ≤ q j)
    (hr : ∀ n, 0 ≤ r n) (hs : Summable r) (he : ∀ n, 4 * q (n/6) ≤ r n) :
    Expansion T (fun w => Dominated w r) := by
  obtain ⟨A,h₀,hA,hl,hb⟩ := dyadic_differences hq hp ht h
  choose f v hd hn hm using fun j => (hl j).split
  have hw : Dominated (size (flatten f) (flatten v)) r :=
    size_flat (slot_profile hm (fun j i => (hn j i).trans (hb j)) hq hr he)
  exact ⟨_,_,assemble_rows h₀ hA hd (summable_transfer hw (size_nn _ _) hs hr).1,hw⟩

end CondensedAnalytic.LiquidTheory.Approx
