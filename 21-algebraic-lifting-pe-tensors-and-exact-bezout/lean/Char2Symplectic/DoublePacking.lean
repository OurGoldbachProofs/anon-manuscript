import Char2Symplectic.Valuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Module

variable {I J : Type} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A full shared pair has room for no other input. The two slots
are the two consecutive arcs at the input. -/
theorem fullDistinct (next : I → I) (noTwo : ∀ i, next (next i) ≠ i)
    (left right : I → J → ℕ)
    (cap : ∀ i j p, i ≠ j → left i p + left j p ≤ 2 ∧ right i p + right j p ≤ 2)
    (i j : I) (p : J)
    (takeI : (left i p = 2 ∧ right (next i) p = 2) ∨
      (right i p = 2 ∧ left (next i) p = 2))
    (takeJ : (left j p > 0 ∧ right (next j) p > 0) ∨
      (right j p > 0 ∧ left (next j) p > 0)) : i = j := by
  by_contra diff
  have c := cap i j p diff
  have d : next i ≠ j ∨ i ≠ next j := by
    by_contra! h
    apply noTwo i
    rw [h.1,h.2.symm]
  rcases d with h|h
  · have g := cap (next i) j p h
    omega
  · have g := cap i (next j) p h
    omega

/-- A single available pair with overlap at least two must be full
when one orientation needs two copies at every used root. -/
theorem onlyPair (a b c d : ℕ) (ca : a+b ≤ 2) (cb : c+d ≤ 2)
    (twice : (0 < a → 0 < d → a = 2) ∧ (0 < c → 0 < b → c = 2))
    (cover : 2 ≤ min a d + min b c) :
    (a = 2 ∧ d = 2) ∨ (b = 2 ∧ c = 2) := by omega

theorem atMostFour [Fintype J] (size : Fintype.card J = 4)
    (k : ℕ)
    (assigned : Fin (k-2) → J) (different : Function.Injective assigned)
    (u v : J) (unused : ∀ i, assigned i ≠ u ∧ assigned i ≠ v)
    (separate : u ≠ v) : k ≤ 4 := by
  classical
  let f : Fin (k-2) ⊕ Bool → J := Sum.elim assigned (fun b => if b then u else v)
  have inj : Function.Injective f := by
    rintro (i|b) (j|c) h
    · exact congrArg Sum.inl (different h)
    · cases c <;> simp [f,(unused i).1,(unused i).2] at h
    · cases b <;> simp [f,Ne.symm (unused j).1,Ne.symm (unused j).2] at h
    · cases b <;> cases c <;> simp_all [f,Ne.symm separate]
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,size] at h
  omega

/-- The two physical neighbours have to occupy different full
supports or both touch at least two of the remaining pairs. -/
theorem packing [Fintype J] (size : Fintype.card J = 4)
    (k : ℕ)
    (assigned : Fin (k-2) → J) (different : Function.Injective assigned)
    (L R : Set J) (l : L.Nonempty) (r : R.Nonempty)
    (room : ∀ i, assigned i ∉ L ∪ R)
    (one : ∀ p, L = {p} → p ∉ R) : k ≤ 4 := by
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  have distinct : ∃ a ∈ L, a ≠ v := by
    by_contra! h
    have eq : L = {v} := Set.ext fun x => ⟨fun hx => h x hx,by
      intro e
      rw [Set.mem_singleton_iff] at e
      rwa [e,← h u hu]⟩
    exact one v eq hv
  obtain ⟨a,ha,ne⟩ := distinct
  exact atMostFour size k assigned different a v
    (fun i => ⟨fun e => room i (.inl (e.symm ▸ ha)),fun e => room i (.inr (e.symm ▸ hv))⟩) ne

/-- When an overlap has dimension two, a two-dimensional orbit
already fills it and would give a common invariant plane. -/
theorem overlapPlane [FiniteDimensional K V] (A B : End K V)
    (W U : Submodule K V) (inW : U ≤ W)
    (stableW : ∀ v ∈ W, A v ∈ W) (stableU : ∀ v ∈ U, B v ∈ U)
    (small : finrank K W = 2)
    (exclude : ∀ Z : Submodule K V, finrank K Z = 2 →
      (∀ v ∈ Z, A v ∈ Z) → (∀ v ∈ Z, B v ∈ Z) → False) :
    finrank K U ≤ 1 := by
  by_contra! large
  have eq := Submodule.eq_of_le_of_finrank_le inW (by omega)
  subst U
  exact exclude W small stableW stableU

end Char2Symplectic.Spectrum
