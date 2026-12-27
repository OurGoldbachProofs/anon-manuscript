import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V E : Type} [DecidableEq V]

/-- A subset of the directed edges is Eulerian if indegree equals outdegree
at every vertex. Connectivity is irrelevant. -/
noncomputable def eulerianSets (s : Finset E) (a b : E → V) : Finset (Finset E) :=
  s.powerset.filter (fun t => hist t a = hist t b)

theorem mem_eulerianSets {s t : Finset E} {a b : E → V} :
    t ∈ eulerianSets s a b ↔ t ⊆ s ∧
      ∀ v, (t.filter (fun i => a i = v)).card = (t.filter (fun i => b i = v)).card := by
  rw [eulerianSets, Finset.mem_filter, Finset.mem_powerset, Finsupp.ext_iff]
  simp only [hist_apply]

theorem eulerian_coeff (s : Finset E) (a b : E → V) :
    (graphPolynomial ℤ s a b).coeff (hist s a) =
      ∑ t ∈ eulerianSets s a b, (-1 : ℤ) ^ t.card := by
  classical
  rw [orientation_coeff, eulerianSets]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun ht => reversal_preserves_iff ht a b

theorem parity_difference (u : Finset (Finset E)) :
    (∑ t ∈ u, (-1 : ℤ) ^ t.card) =
      ((u.filter (fun t => Even t.card)).card : ℤ) -
       (u.filter (fun t => Odd t.card)).card := by
  calc
    _ = ∑ t ∈ u, ((if Even t.card then (1 : ℤ) else 0) -
                     (if Odd t.card then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases h : Even t.card
      · simp [h, h.neg_one_pow, ← Nat.not_even_iff_odd]
      simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow, ← Nat.not_even_iff_odd]
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

/-- The oriented Alon–Tarsi condition gives a winning online strategy. -/
theorem alon_tarsi [Fintype V] (s : Finset E) (a b : E → V)
    (h : ((eulerianSets s a b).filter (fun t => Even t.card)).card ≠
         ((eulerianSets s a b).filter (fun t => Odd t.card)).card) :
    Paintable (adjacent s a b) (fun v => (s.filter (fun i => a i = v)).card + 1) := by
  have hc : (graphPolynomial ℤ s a b).coeff (hist s a) ≠ 0 := by
    rw [eulerian_coeff, parity_difference, sub_ne_zero]
    exact_mod_cast h
  simpa only [hist_apply] using graph_paintable hc

end Lec.Poly
