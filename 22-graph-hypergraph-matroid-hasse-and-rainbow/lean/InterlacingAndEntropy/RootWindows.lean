module
public import InterlacingAndEntropy.CommonCuts

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Interlacing

open Finset Polynomial
variable {d : ℕ} {I : Type} [Fintype I]

def slide (t : ℝ) (y : Fin d → ℝ) (j : Fin d) := y j + t * j.val

theorem move_apart (r : I → Fin d → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hone : ∑ i, w i = 1) {l u : Fin d → ℝ} (hl : ∀ j i, l j ≤ r i j)
    (hu : ∀ j i, r i j ≤ u j) (hs : ∀ j k, j < k → u j ≤ l k) (hlu : l ≤ u)
    {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ Set.Icc l u, mix (fun i => slide t (r i)) w = monicList (slide t y) := by
  have hsep (j k : Fin d) (h : j < k) : slide t u j < slide t l k :=
    add_lt_add_of_le_of_lt (hs j k h) (mul_lt_mul_of_pos_left
      (Nat.cast_lt.mpr h) ht)
  have hw' := in_window (fun i => slide t (r i)) w hw (l := slide t l) (u := slide t u)
    (fun j i => add_le_add_left (hl j i) _) (fun j i => add_le_add_left (hu j i) _)
    (fun j k h => (hsep j k h).le) (fun j => add_le_add_left (hlu j) _)
  choose z hz he using hw'
  have hm : StrictMono z := fun j k h => (hz j).2.trans_lt ((hsep j k h).trans_le (hz k).1)
  refine ⟨fun j => z j - t * j.val, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · exact le_sub_iff_add_le.mpr (hz j).1
  · exact sub_le_iff_le_add.mpr (hz j).2
  · have e : slide t (fun j => z j - t * j.val) = z := by ext; simp [slide]
    rw [e]
    exact interpolate _ w hone z hm.injective he

theorem factor_windows (r : I → Fin d → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hone : ∑ i, w i = 1) {l u : Fin d → ℝ} (hl : ∀ j i, l j ≤ r i j)
    (hu : ∀ j i, r i j ≤ u j) (hs : ∀ j k, j < k → u j ≤ l k) (hlu : l ≤ u) :
    ∃ y ∈ Set.Icc l u, mix r w = monicList y := by
  let S : Set (ℝ × Set.Icc l u) := ⋂ x : ℝ, {p |
    (∑ i, w i * ∏ j, (x - slide p.1 (r i) j)) = ∏ j, (x - slide p.1 p.2.val j)}
  have hc : IsClosed (Prod.fst '' S) := by
    apply isClosedMap_fst_of_compactSpace
    apply isClosed_iInter
    intro x
    unfold slide
    apply isClosed_eq
    · fun_prop
    · exact continuous_finsetProd _ fun j _ => continuous_const.sub
        (((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).add
          (continuous_fst.mul continuous_const))
  have hint : Set.Ioi (0 : ℝ) ⊆ Prod.fst '' S := by
    intro t ht
    obtain ⟨y, hy, h⟩ := move_apart r w hw hone hl hu hs hlu ht
    refine ⟨(t, ⟨y, hy⟩), Set.mem_iInter.mpr fun x => ?_, rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_mix, eval_list] using congrArg (eval x) h
  have ht := hc.closure_subset_iff.mpr hint
  rw [closure_Ioi] at ht
  obtain ⟨⟨t,y⟩, h, ht0⟩ := ht (le_rfl : (0:ℝ) ∈ Set.Ici 0)
  change t = 0 at ht0
  subst t
  refine ⟨y.val, y.property, Polynomial.funext fun x => ?_⟩
  have h' := Set.mem_iInter.mp h x
  simp only [Set.mem_ofPred_eq, slide, zero_mul, add_zero] at h'
  simpa only [eval_mix, eval_list] using h'

/-- The ordered roots of the convex mixture meet every coordinate window.
The two selections may choose different members of the family. -/
theorem selection (r : I → Fin d → ℝ) (h : Weak r)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) :
    ∃ y : Fin d → ℝ, Monotone y ∧ mix r w = monicList y ∧
      ∀ j, (∃ i, r i j ≤ y j) ∧ (∃ i, y j ≤ r i j) := by
  have : Nonempty I := by
    by_contra! he
    simp at hone
  choose a _ ha using fun j => exists_min_image univ (fun i => r i j) univ_nonempty
  choose b _ hb using fun j => exists_max_image univ (fun i => r i j) univ_nonempty
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := factor_windows r w hw hone
    (l := fun j => r (a j) j) (u := fun j => r (b j) j)
    (fun j i => ha j i (mem_univ _)) (fun j i => hb j i (mem_univ _))
    (fun j k hj => h j k hj _ _) (fun j => ha j _ (mem_univ _))
  refine ⟨y, ?_, he, fun j => ⟨⟨a j, hy j⟩, ⟨b j, hy' j⟩⟩⟩
  intro j k hj
  rcases hj.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hy' j).trans ((h j k hlt _ _).trans (hy k))

end InterlacingAndEntropy.Interlacing
