import NoetherCalogeroMoserAndBrauerObstructions.NcmBSubtypeAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Equiv Equiv.Perm

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem brauer_swap_commutes (g : Perm X) (x y : X) (hx : g x = x) (hy : g y = y) :
    g * swap x y = swap x y * g := by
  ext t
  simp only [Perm.mul_apply, g.injective.map_swap, hx, hy]

/-- The centralizer of a three-cycle acts transitively on its fixed points
when there are at least three such points. -/
theorem brauer_fixed_exchange (h : 6 ≤ Nat.card X) (g : alternatingGroup X)
    (hg : g.val.support.card = 3) (x y : X) (hx : g • x = x) (hy : g • y = y)
    (he : x ≠ y) : ∃ k : alternatingGroup X, g*k = k*g ∧ k • x = y := by
  have hs : (insert x (insert y g.val.support)).card < (Finset.univ : Finset X).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have h₁ := Finset.card_insert_le x (insert y g.val.support)
    have h₂ := Finset.card_insert_le y g.val.support
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  simp only [Finset.mem_insert, mem_support, not_or, not_not] at hz
  refine ⟨⟨swap x y * swap y z, ?_⟩,?_,?_⟩
  · rw [mem_alternatingGroup,map_mul,sign_swap he,sign_swap (Ne.symm hz.2.1)]
    simp
  · apply Subtype.ext
    change g.val * (swap x y * swap y z) = (swap x y * swap y z) * g.val
    rw [← mul_assoc, brauer_swap_commutes g.val x y hx hy, mul_assoc,
      brauer_swap_commutes g.val y z hy hz.2.2, mul_assoc]
  · change (swap x y * swap y z) x = y
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne he (Ne.symm hz.1), swap_apply_left]

theorem brauer_point_difference {c : unramifiedCocycles (alternatingGroup X)}
    {D : alternatingGroup X → X → BrauerPhase} (hd : HasPhaseDefect c.val D)
    (h : 6 ≤ Nat.card X) (g : alternatingGroup X) (x y : X)
    (hx : g • x = x) (hy : g • y = y) : D g x = D g y := by
  by_cases e : x = y
  · rw [e]
  let p := fun z : X => z ≠ x ∧ z ≠ y
  let j := brauerExtend p
  have fx (t : alternatingGroup (Subtype p)) : j t • x = x :=
    brauerExtend_fixes _ x (by simp [p])
  have fy (t : alternatingGroup (Subtype p)) : j t • y = y :=
    brauerExtend_fixes _ y (by simp [p])
  let χ : alternatingGroup (Subtype p) →* Multiplicative BrauerPhase :=
    MonoidHom.mk' (fun t => Multiplicative.ofAdd (D (j t) x - D (j t) y)) (by
      intro t u
      change D (j (t*u)) x - D (j (t*u)) y = (D (j t) x - D (j t) y) + (D (j u) x - D (j u) y)
      rw [map_mul, phase_diff_mul hd, fx, fy])
  have htop : (⊤ : Subgroup (alternatingGroup (Subtype p))) ≤ χ.ker := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro t ht
    have hc : (j t).val.support.card = 3 := by
      change (ofSubtype t.val).support.card = 3
      rw [support_ofSubtype, Finset.card_map]
      exact IsThreeCycle.card_support ht
    obtain ⟨k,hk,hk'⟩ := brauer_fixed_exchange h _ hc x y (fx t) (fy t) e
    have eq := phase_fixed_exchange hd _ _ hk x (fx t)
    rw [hk'] at eq
    change D (j t) x - D (j t) y = 0
    exact sub_eq_zero.mpr eq.symm
  obtain ⟨t,ht⟩ := brauerExtend_range p g (by
    intro z hz
    by_cases hzx : z = x
    · exact hzx.symm ▸ hx
    by_cases hzy : z = y
    · exact hzy.symm ▸ hy
    exact (hz ⟨hzx,hzy⟩).elim)
  rw [← ht]
  exact sub_eq_zero.mp (show D (j t) x - D (j t) y = 0 from
    htop (Subgroup.mem_top t))

end NoetherCalogeroMoserAndBrauerObstructions
