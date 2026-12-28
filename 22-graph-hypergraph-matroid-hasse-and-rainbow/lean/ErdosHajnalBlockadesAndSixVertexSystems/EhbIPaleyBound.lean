import ErdosHajnalBlockadesAndSixVertexSystems.EhbIAvoid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem paley_dual {x y : ℕ} (e : Dual x y) (h : InducedFree (graph 6 x) paley17) :
    InducedFree (graph 6 y) paley17 := by
  obtain ⟨i⟩ := e
  have hc : InducedFree (graph 6 x)ᶜ paley17ᶜ := inducedFree_compl.mpr h
  have d := SimpleGraph.Embedding.complEquiv flip17
  rw [compl_compl] at d
  exact inducedFree_restrict (inducedFree_enlarge hc i.toEmbedding) d

theorem paley_separation :
    ∀ x ∈ [1465,3443,3440,7916], IsPrime (graph 6 x) ∧ InducedFree (graph 6 x) paley17 := by
  intro x hx
  refine ⟨(prime_representative.mp
    ((show ∀ y ∈ [1465,3443,3440,7916], y ∈ prime6 by decide +kernel) x hx)).2, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact absent1465
  · exact paley_dual (duals_verified (1465,3443) (by decide +kernel)) absent1465
  · exact absent3440
  · exact paley_dual (duals_verified (3440,7916) (by decide +kernel)) absent3440

theorem paley_upper {c C : ℝ} {N x : ℕ} (hx : x ∈ [1465,3443,3440,7916])
    (h : ScaledEH (graph 6 x) c C N) :
    c ≤ Real.log 3 / Real.log 17 := by
  obtain ⟨hp,hf⟩ := paley_separation x hx
  simpa [size17] using prime_scaled_bound hp hf (by simp) h

end Ehb
