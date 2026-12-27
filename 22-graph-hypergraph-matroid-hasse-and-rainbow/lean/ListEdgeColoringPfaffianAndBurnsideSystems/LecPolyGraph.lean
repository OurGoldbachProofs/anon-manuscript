import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolySchauz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V E R : Type} [CommRing R]

/-- A finite edge-indexed graph polynomial. Repeated endpoint pairs represent
parallel edges. The first endpoint fixes the sign of each factor. -/
noncomputable def graphPolynomial (R : Type) [CommRing R] (s : Finset E) (a b : E → V) :
    MvPolynomial V R :=
  ∏ e ∈ s, (MvPolynomial.X (a e) - MvPolynomial.X (b e))

def adjacent (s : Finset E) (a b : E → V) (i j : V) : Prop :=
  ∃ e ∈ s, (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)

variable [DecidableEq V] {s : Finset E} {a b : E → V} {G : V → V → Prop}

theorem graphPolynomial_rename_zero {i j : V} (h : adjacent s a b i j) :
    MvPolynomial.rename (merge i j) (graphPolynomial R s a b) = 0 := by
  obtain ⟨e, he, h⟩ := h
  have hd : merge i j i = merge i j j := by
    by_cases hh : j = i <;> simp [merge, hh]
  rw [graphPolynomial, map_prod]
  apply Finset.prod_eq_zero he
  rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, hd, sub_self]

theorem graphPolynomial_avoids (u : Finset V) (h : ∀ i j, G i j → adjacent s a b i j) :
    Avoids G u (graphPolynomial R s a b) :=
  fun i _ j _ h' => graphPolynomial_rename_zero (h i j h')

variable [Fintype V] {f : V → ℕ} {d : V →₀ ℕ}

/-- The graph polynomial criterion in a form allowing redundant factors,
as well as arbitrary coefficient rings. -/
theorem graph_paintable_of_cover (h : ∀ i j, G i j → adjacent s a b i j)
    (hc : (graphPolynomial R s a b).coeff d ≠ 0) (hf : ∀ i, d i < f i) :
    Paintable G f :=
  win hc (graphPolynomial_avoids _ h) (fun i _ => hf i)

theorem graph_paintable (hc : (graphPolynomial R s a b).coeff d ≠ 0) :
    Paintable (adjacent s a b) (fun i => d i + 1) :=
  graph_paintable_of_cover (fun _ _ h => h) hc (fun _ => Nat.lt_succ_self _)

omit [DecidableEq V] [Fintype V] in
theorem loop_forces_zero {e : E} (he : e ∈ s) (h : a e = b e) :
    graphPolynomial R s a b = 0 := by
  apply Finset.prod_eq_zero he
  rw [h, sub_self]

end Lec.Poly
