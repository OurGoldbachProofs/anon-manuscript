import TutteFlowBoundaryPotentialSystems.TfbCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Rounding

variable {V E : Type} [DecidableEq V] [Fintype E]

def Bits (g : E → ℤ) : Prop := ∀ e, g e = 0 ∨ g e = 1

def fromEnd (G : Network V E) (g : E → ℤ) (e : E) : V :=
  if g e = 1 then G.src e else G.tgt e

def toEnd (G : Network V E) (g : E → ℤ) (e : E) : V :=
  if g e = 1 then G.tgt e else G.src e

/-- A path carries one unit of discrepancy. Every used edge began at a
previously reached vertex, so the first visit leaves outgoing edges free. -/
inductive Visit (G : Network V E) (g : E → ℤ) (s : V) : V → Prop
  | reach (v : V) (f : E → ℤ) (bit : Bits f)
      (net : boundary G f = boundary G g - point s 1 + point v 1)
      (past : ∀ e, f e ≠ g e → Visit G g s (fromEnd G g e)) : Visit G g s v

variable {G : Network V E} {g : E → ℤ} {s : V}

theorem initial (G : Network V E) (s : V) (hg : Bits g) : Visit G g s s :=
  .reach s g hg (by abel) (fun _ h => False.elim (h rfl))

theorem fresh {v : V} (h : Visit G g s v) :
    ∃ f, Bits f ∧ boundary G f = boundary G g - point s 1 + point v 1 ∧
      (∀ e, f e ≠ g e → Visit G g s (fromEnd G g e)) ∧
      ∀ e, fromEnd G g e = v → f e = g e := by
  induction h with
  | reach v f bit net past ih =>
    by_cases ht : ∀ e, fromEnd G g e = v → f e = g e
    · exact ⟨f,bit,net,past,ht⟩
    push Not at ht
    obtain ⟨e,he,ne⟩ := ht
    rw [← he]
    exact ih e ne

theorem step (e : E) (h : Visit G g s (fromEnd G g e)) :
    Visit G g s (toEnd G g e) := by
  classical
  obtain ⟨f,bit,net,past,free⟩ := fresh h
  have eq := free e rfl
  let a : ℤ := if g e = 1 then -1 else 1
  let d := fun i => if i = e then a else 0
  have bd : boundary G d = -point (fromEnd G g e) (1 : ℤ) + point (toEnd G g e) 1 := by
    funext x
    rw [boundary_apply, Fintype.sum_eq_single e]
    · simp only [d, ite_true, a, fromEnd, toEnd, point, Pi.add_apply, Pi.neg_apply]
      split_ifs <;> omega
    · intro i ne
      simp [d,ne]
  refine Visit.reach _ (f+d) ?_ ?_ ?_
  · intro i
    by_cases hi : i = e
    · subst i
      have he := bit e
      simp only [Pi.add_apply, d, ite_true, a]
      split <;> omega
    simpa [d,hi] using bit i
  · rw [boundary_add, net, bd]
    abel
  · intro i ne
    by_cases hi : i = e
    · subst i
      exact h
    exact past i (by simpa [d,hi] using ne)

def cost [Fintype V] (G : Network V E) (y : V → ℤ) (f : E → ℤ) : ℕ :=
  ∑ v, (boundary G f v - y v).toNat

theorem no_deficit [Fintype V] (y : V → ℤ) (hs : y s < boundary G g s)
    (opt : ∀ f, Bits f → cost G y g ≤ cost G y f) {v : V} (h : Visit G g s v) :
    y v ≤ boundary G g v := by
  by_contra! neg
  obtain ⟨f,bit,net,_⟩ := fresh h
  have ne : v ≠ s := by intro e; subst v; omega
  apply (opt f bit).not_gt
  unfold cost
  apply Finset.sum_lt_sum
  · intro u _
    rw [net, Pi.add_apply, Pi.sub_apply]
    by_cases huv : v = u
    · subst u
      simp only [point, Ne.symm ne, ↓reduceIte]
      omega
    simp only [point, huv, ↓reduceIte]
    split <;> omega
  · refine ⟨s, Finset.mem_univ _, ?_⟩
    rw [net, Pi.add_apply, Pi.sub_apply]
    simp only [point, ne, ↓reduceIte]
    omega

theorem difference_boundary (G : Network V E) (g : E → ℤ) (x : E → ℝ) (v : V) :
    boundary G (fun e => (g e : ℝ) - x e) v = ((boundary G g v : ℤ) : ℝ) - boundary G x v := by
  have cast : boundary G (fun e => (g e : ℝ)) v = ((boundary G g v : ℤ) : ℝ) :=
    boundary_map G g (Int.castRingHom ℝ).toAddMonoidHom v
  rw [←cast, boundary_apply, boundary_apply, boundary_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

theorem cut_upper (x : E → ℝ) (δ : ℝ) (nonneg : 0 ≤ δ)
    (bound : ∀ e, -δ ≤ x e ∧ x e ≤ 1 + δ) (hg : Bits g)
    (R : Finset V) (closed : ∀ e, fromEnd G g e ∈ R → toEnd G g e ∈ R) :
    ∑ v ∈ R, boundary G (fun e => (g e : ℝ) - x e) v ≤ (Fintype.card E : ℝ) * δ := by
  simp only [boundary_apply]
  rw [Finset.sum_comm]
  have c : (Fintype.card E : ℝ) * δ = ∑ _e : E, δ := by simp
  rw [c]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨lo,hi⟩ := bound e
  have endpt := closed e
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  rcases hg e with h | h <;>
    simp [fromEnd, toEnd, h] at endpt ⊢
  all_goals
    split_ifs <;> grind

variable [Fintype V]

theorem no_excess (y : V → ℤ) (x : E → ℝ) (δ : ℝ) (nonneg : 0 ≤ δ)
    (small : (Fintype.card E : ℝ) * δ < 1) (bound : ∀ e, -δ ≤ x e ∧ x e ≤ 1 + δ)
    (net : ∀ v, boundary G x v = y v) (hg : Bits g)
    (opt : ∀ f, Bits f → cost G y g ≤ cost G y f) (s : V) :
    boundary G g s ≤ y s := by
  classical
  by_contra! pos
  let R := Finset.univ.filter (Visit G g s)
  have mem (v : V) : v ∈ R ↔ Visit G g s v := by simp [R]
  have positive : (0 : ℤ) < ∑ v ∈ R, (boundary G g v - y v) := by
    exact Finset.sum_pos' (fun v hv => sub_nonneg.mpr
      (no_deficit y pos opt ((mem v).mp hv))) ⟨s,(mem _).mpr (initial G s hg),sub_pos.mpr pos⟩
  have low : 1 ≤ ∑ v ∈ R, (((boundary G g v : ℤ) : ℝ) - (y v : ℝ)) := by
    have one : (1 : ℤ) ≤ ∑ v ∈ R, (boundary G g v - y v) := positive
    exact_mod_cast one
  have h := cut_upper x δ nonneg bound hg R (G := G)
    (fun e m => (mem _).mpr (step e ((mem _).mp m)))
  simp only [difference_boundary, net] at h
  exact small.not_ge (low.trans h)

/-- Binary rounding with a strict aggregate slack below one. -/
theorem exact_bits (G : Network V E) (y : V → ℤ) (x : E → ℝ) (δ : ℝ)
    (nonneg : 0 ≤ δ) (small : (Fintype.card E : ℝ) * δ < 1)
    (bound : ∀ e, -δ ≤ x e ∧ x e ≤ 1 + δ) (net : ∀ v, boundary G x v = y v) :
    ∃ g : E → ℤ, Bits g ∧ boundary G g = y := by
  classical
  have ex : ∃ n : ℕ, ∃ f, Bits f ∧ cost G y f = n :=
    ⟨_, 0, fun _ => Or.inl rfl, rfl⟩
  obtain ⟨g,hg,eq⟩ := Nat.find_spec ex
  have opt (f) (hf : Bits f) : cost G y g ≤ cost G y f := by
    rw [eq]
    exact Nat.find_min' ex ⟨f,hf,rfl⟩
  have le := no_excess y x δ nonneg small bound net hg opt
  have sy : (∑ v, y v) = 0 := by
    have real : ∑ v, (y v : ℝ) = 0 := by simp only [← net, boundary_total]
    exact_mod_cast real
  refine ⟨g,hg,?_⟩
  funext v
  apply le_antisymm (le v)
  by_contra! hv
  have lt : (∑ u, boundary G g u) < ∑ u, y u :=
    Finset.sum_lt_sum (fun u _ => le u) ⟨v, Finset.mem_univ _,hv⟩
  rw [boundary_total, sy] at lt
  exact lt_irrefl _ lt

end Rounding

end Tfb
