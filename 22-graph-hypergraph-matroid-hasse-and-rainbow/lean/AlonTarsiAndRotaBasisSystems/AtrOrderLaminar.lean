import AlonTarsiAndRotaBasisSystems.AtrOrderNetwork
import Mathlib.Data.Fintype.Perm

/-!
# Capacity bounds on nested and disjoint regions

Replace an inclusion-minimal region by a pool of capacity-many slots. Membership
in all other regions is constant on the chosen region, so every surviving
constraint pulls back to the predecessor layer. A finite-obstruction argument
removes the finiteness restriction on the family of quotas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order

variable {I J X : Type*}

/-- Any failure of the orderability condition has a finite subfamily of witnesses
since there are only finitely many permutations of the index type. -/
theorem stable_of_finite [Finite I] (P : (I → X) → Prop) (Q : J → (I → X) → Prop)
    (h : ∀ F : Finset J, Stable (fun x => P x ∧ ∀ j ∈ F, Q j x)) :
    Stable (fun x => P x ∧ ∀ j, Q j x) := by
  classical
  let inst := Fintype.ofFinite I
  constructor
  · intro x y hx hy
    by_contra hn
    push Not at hn
    have fail : ∀ e : Equiv.Perm I, ∃ F : Finset J, ∃ s : Set I,
        ¬ (P (mix x (y ∘ e) s) ∧ ∀ j ∈ F, Q j (mix x (y ∘ e) s)) := by
      intro e
      obtain ⟨s, hs⟩ := hn e
      by_cases hp : P (mix x (y ∘ e) s)
      · obtain ⟨j, hj⟩ := hs hp
        exact ⟨{j}, s, fun hq => hj (hq.2 j (Finset.mem_singleton_self j))⟩
      · exact ⟨∅, s, fun hq => hp hq.1⟩
    choose F s hf using fail
    let T := Finset.univ.biUnion F
    obtain ⟨e, he⟩ := (h T).1 x y ⟨hx.1, fun j _ => hx.2 j⟩ ⟨hy.1, fun j _ => hy.2 j⟩
    exact hf e ⟨(he (s e)).1, fun j hj =>
      (he (s e)).2 j (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hj⟩)⟩
  · intro x hx e
    have h' (F : Finset J) := (h F).2 x ⟨hx.1, fun j _ => hx.2 j⟩ e
    exact ⟨(h' ∅).1, fun j => (h' {j}).2 j (Finset.mem_singleton_self _)⟩

/-- Dedicated slots outside the chosen region and a common pool inside. -/
abbrev Pool (A : Set X) (b : ℕ) := X ⊕ {_t : Fin b // A.Nonempty}

noncomputable def project (A : Set X) (b : ℕ) : Pool A b → X :=
  Sum.elim id (fun t => Classical.choose t.property)

def access (A : Set X) (b : ℕ) : Pool A b → X → Prop :=
  Sum.elim (fun z u => u = z ∧ u ∉ A) (fun _ u => u ∈ A)

theorem access_mem {A B : Set X} {b : ℕ} {z : Pool A b} {u : X} (h : access A b z u)
    (hB : A ⊆ B ∨ Disjoint A B) : project A b z ∈ B ↔ u ∈ B := by
  cases z with
  | inl w => exact (show u = w from h.1) ▸ Iff.rfl
  | inr t =>
    have ht : project A b (.inr t) ∈ A := Classical.choose_spec t.property
    rcases hB with hs | hd
    · exact iff_of_true (hs ht) (hs h)
    · exact iff_of_false (Set.disjoint_left.mp hd ht) (Set.disjoint_left.mp hd h)

theorem access_bound {A : Set X} {b : ℕ} {x : I → X} {y : I → Pool A b}
    (hy : Function.Injective y) (h : ∀ i, access A b (y i) (x i)) :
    (x ⁻¹' A).ncard ≤ b := by
  classical
  have hall : ∀ i : x ⁻¹' A, ∃ t : {_t : Fin b // A.Nonempty}, y i = .inr t := by
    intro i
    have hi := h i
    cases ht : y i with
    | inl z =>
      rw [ht] at hi
      exact (hi.2 i.property).elim
    | inr t => exact ⟨t, rfl⟩
  choose f hf using hall
  have hinj : Function.Injective (fun i => (f i).val) := by
    intro i j hij
    exact Subtype.ext (hy ((hf i).trans ((congrArg Sum.inr (Subtype.ext hij)).trans (hf j).symm)))
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ hinj

theorem access_lift [Finite I] {A : Set X} {b : ℕ} {x : I → X} (hx : Function.Injective x)
    (h : (x ⁻¹' A).ncard ≤ b) :
    ∃ y : I → Pool A b, Function.Injective y ∧ ∀ i, access A b (y i) (x i) := by
  classical
  let inst := Fintype.ofFinite (x ⁻¹' A)
  obtain ⟨f⟩ : Nonempty ((x ⁻¹' A) ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact h)
  let y : I → Pool A b := fun i =>
    if hi : x i ∈ A then .inr ⟨f ⟨i, hi⟩, x i, hi⟩ else .inl (x i)
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    by_cases hi : x i ∈ A <;> by_cases hj : x j ∈ A <;> simp [y, hi, hj] at hij
    · exact congrArg Subtype.val (f.injective (congrArg Subtype.val hij))
    · exact hx hij
  · intro i
    by_cases hi : x i ∈ A <;> simp [y, hi, access]

/-- Lists subject to region capacities, indexed by a finite selection of constraints. -/
def Restricted (F : Finset J) (S : J → Set X) (b : J → ℕ) (x : I → X) : Prop :=
  Function.Injective x ∧ ∀ j ∈ F, (x ⁻¹' S j).ncard ≤ b j

theorem restricted_step [Finite I] [DecidableEq J] (F : Finset J)
    (S : J → Set X) (b : J → ℕ) {a : J} (ha : a ∈ F)
    (hs : ∀ j ∈ F, S a ⊆ S j ∨ Disjoint (S a) (S j)) :
    Restricted (I := I) F S b =
      Layer (Restricted (F.erase a) (fun j => project (S a) (b a) ⁻¹' S j) b)
        (access (S a) (b a)) := by
  funext x
  have he (y : I → Pool (S a) (b a)) (hy : ∀ i, access (S a) (b a) (y i) (x i))
      (j : J) (hj : j ∈ F) :
      y ⁻¹' (project (S a) (b a) ⁻¹' S j) = x ⁻¹' S j :=
    Set.ext (fun i => access_mem (hy i) (hs j hj))
  apply propext
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨y, hy, hr⟩ := access_lift hx (hb a ha)
    refine ⟨hx, y, ⟨hy, ?_⟩, hr⟩
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    rw [he y hr j hj']
    exact hb j hj'
  · rintro ⟨hx, y, ⟨hy, hb⟩, hr⟩
    refine ⟨hx, ?_⟩
    intro j hj
    by_cases h : j = a
    · subst j
      exact access_bound hy hr
    · rw [← he y hr j hj]
      exact hb j (Finset.mem_erase_of_ne_of_mem h hj)



def LaminarOn (F : Finset J) (S : J → Set X) : Prop :=
  ∀ a ∈ F, ∀ j ∈ F, S a ⊆ S j ∨ S j ⊆ S a ∨ Disjoint (S a) (S j)

theorem stable_restricted [Finite I] (F : Finset J) (S : J → Set X) (b : J → ℕ)
    (h : LaminarOn F S) : Stable (Restricted (I := I) F S b) := by
  classical
  induction F using Finset.strongInductionOn generalizing X with
  | _ F ih =>
    by_cases hf : F.Nonempty
    · obtain ⟨a, ha, hm⟩ := Finset.exists_minimalFor S F hf
      have hs : ∀ j ∈ F, S a ⊆ S j ∨ Disjoint (S a) (S j) := by
        intro j hj
        rcases h a ha j hj with hsub | hsub | hd
        · exact Or.inl hsub
        · exact Or.inl (hm hj hsub)
        · exact Or.inr hd
      rw [restricted_step F S b ha hs]
      apply Stable.layer
      apply ih (F.erase a) (Finset.erase_ssubset ha)
      intro i hi j hj
      rcases h i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) with hu | hu | hd
      · exact Or.inl (Set.preimage_mono hu)
      · exact Or.inr (Or.inl (Set.preimage_mono hu))
      · exact Or.inr (Or.inr (Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hd hx hy))
    · have he : Restricted (I := I) F S b = Function.Injective := by
        funext x
        simp [Restricted, Finset.not_nonempty_iff_eq_empty.mp hf]
      rw [he]
      exact stable_free

def Laminar (S : J → Set X) : Prop :=
  ∀ a j, S a ⊆ S j ∨ S j ⊆ S a ∨ Disjoint (S a) (S j)

def Quotas (S : J → Set X) (b : J → ℕ) (x : I → X) : Prop :=
  Function.Injective x ∧ ∀ j, (x ⁻¹' S j).ncard ≤ b j

theorem stable_laminar [Finite I] (S : J → Set X) (b : J → ℕ) (h : Laminar S) :
    Stable (Quotas (I := I) S b) :=
  stable_of_finite Function.Injective (fun j x => (x ⁻¹' S j).ncard ≤ b j)
    (fun F => stable_restricted F S b (fun i _ j _ => h i j))

/-- Rota arrangements for laminar quotas of arbitrary finite rank. -/
theorem laminar_rota [Fintype I] (S : J → Set X) (b : J → ℕ) (h : Laminar S)
    (B : I → I → X) (hB : ∀ i, Quotas S b (B i)) :
    Rota (Quotas S b) B :=
  (stable_laminar S b h).rota B hB

/-- Partition matroids, with unequal capacities allowed. -/
theorem partition_rota [Fintype I] (f : X → J) (b : J → ℕ)
    (B : I → I → X) (hB : ∀ i, Quotas (fun j => {x | f x = j}) b (B i)) :
    Rota (Quotas (fun j => {x | f x = j}) b) B := by
  refine laminar_rota _ b ?_ B hB
  intro a j
  by_cases h : a = j
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr fun _ ha hj => h (Eq.trans (Eq.symm ha) hj)))

end Atr.Order
