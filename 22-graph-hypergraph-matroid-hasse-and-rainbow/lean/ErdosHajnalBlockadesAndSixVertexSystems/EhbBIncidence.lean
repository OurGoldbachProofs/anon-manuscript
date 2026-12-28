import ErdosHajnalBlockadesAndSixVertexSystems.EhbBCleanPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Count ordered adjacent pairs. In particular both orientations are counted
on the diagonal A = B. -/
noncomputable def links (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (rowIn G x B).card

theorem links_swap (G : SimpleGraph V) (A B : Finset V) :
    links G A B = links G B A := by
  classical
  unfold links rowIn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  by_cases h : G.Adj x y
  · simp [h,h.symm]
  · have h' : ¬ G.Adj y x := fun t => h t.symm
    simp [h,h']

theorem links_union [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (hd : Disjoint A B) (C : Finset V) :
    links G (A ∪ B) C = links G A C + links G B C :=
  Finset.sum_union hd

theorem links_square [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (hd : Disjoint A B) :
    links G (A ∪ B) (A ∪ B) = links G A A + links G B B + 2 * links G B A := by
  rw [links_union G hd, links_swap G A, links_swap G B, links_union G hd,
      links_union G hd, links_swap G A B]
  omega

theorem links_mono_left {A B : Finset V} (G : SimpleGraph V) (h : A ⊆ B) (C : Finset V) :
    links G A C ≤ links G B C :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem links_upper {G : SimpleGraph V} {A B : Finset V} {d p : ℕ}
    (h : ∀ x ∈ A, d * (rowIn G x B).card ≤ p) :
    d * links G A B ≤ A.card * p := by
  rw [links, Finset.mul_sum]
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem links_lower {G : SimpleGraph V} {A B : Finset V} {d p : ℕ}
    (h : ∀ x ∈ A, p ≤ d * (rowIn G x B).card) :
    A.card * p ≤ d * links G A B := by
  rw [links, Finset.mul_sum]
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem links_trivial (G : SimpleGraph V) (A B : Finset V) :
    links G A B ≤ A.card * B.card := by
  simpa only [one_mul] using links_upper (d := 1) (G := G)
    (fun x (_ : x ∈ A) => by
      rw [one_mul]
      exact Finset.card_le_card (show rowIn G x B ⊆ B from fun _ hy => (rowIn_spec.mp hy).1))

/-- Discard vertices with many neighbors in the reference set B. -/
theorem trim_links {G : SimpleGraph V} {A B : Finset V} {d p r : ℕ}
    (hp : 0 < p) (h : r * (d * links G A B) ≤ A.card * p) :
    ∃ T ⊆ A, r * A.card ≤ r * T.card + A.card ∧
      ∀ x ∈ T, d * (rowIn G x B).card < p := by
  classical
  let D := A.filter fun x => p ≤ d * (rowIn G x B).card
  have hd : D ⊆ A := Finset.filter_subset _ _
  have hD : D.card * p ≤ d * links G A B :=
    (links_lower (G := G) (B := B) (A := D)
      (fun _ hx => (Finset.mem_filter.mp hx).2)).trans
      (Nat.mul_le_mul_left _ (links_mono_left G hd _))
  have hb : r * D.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hD).trans h
  refine ⟨A \ D,Finset.sdiff_subset,?_,?_⟩
  · have h' := congrArg (r * ·) (Finset.card_sdiff_add_card_eq_card hd)
    rw [mul_add] at h'
    omega
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_sdiff.mp hx
    exact lt_of_not_ge (fun t => hx₂ (Finset.mem_filter.mpr ⟨hx₁,t⟩))

end Ehb
