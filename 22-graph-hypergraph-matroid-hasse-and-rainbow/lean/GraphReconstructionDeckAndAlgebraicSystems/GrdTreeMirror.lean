import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeLeg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable {n : ℕ} {f : ℕ → V}

theorem treeMirror (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) :
    ∃ r : Equiv.Perm V, (∀ i ≤ n, r (f i) = f (n - i)) ∧
      (∀ x, (∀ i ≤ n, f i ≠ x) → r x = x) ∧ ∀ x, r (r x) = x := by
  classical
  let u (i : Fin (n + 1)) := f i.val
  have hu : Function.Injective u :=
    fun i j he => Fin.ext (hinj _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt) he)
  let e := Equiv.ofInjective u hu
  let r := Fin.revPerm.extendDomain e
  have hr (i : ℕ) (hi : i ≤ n) : r (f i) = f (n - i) := by
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have he : r (f i) = f (Fin.revPerm j).val := Fin.revPerm.extendDomain_apply_image e j
    rw [he, Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.add_sub_add_right]
  have hx (x : V) (h : ∀ i ≤ n, f i ≠ x) : r x = x :=
    Fin.revPerm.extendDomain_apply_not_subtype e
      (fun ⟨i,he⟩ => h _ (Nat.le_of_lt_succ i.isLt) he)
  refine ⟨r, hr, hx, fun x => ?_⟩
  by_cases h : ∃ i ≤ n, f i = x
  · obtain ⟨i,hi,rfl⟩ := h
    rw [hr _ hi, hr _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
  · push Not at h
    rw [hx _ h, hx _ h]

theorem treeMirror_step {r : Equiv.Perm V} (hr : ∀ i ≤ n, r (f i) = f (n - i))
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))) (i : ℕ) (hi : i < n) :
    G.Adj (r (f i)) (r (f (i + 1))) := by
  rw [hr _ hi.le, hr _ hi]
  have e := (hadj (n - (i + 1)) (by omega)).symm
  rwa [show n - (i + 1) + 1 = n - i by omega] at e

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable {n : ℕ} {f : ℕ → V}

theorem treeMirror_card {r : Equiv.Perm V} (hp : TreeCardMap G H c p)
    (hr : ∀ i ≤ n, r (f i) = f (n - i))
    (hx : ∀ x, (∀ i ≤ n, f i ≠ x) → r x = x)
    (hi : ∀ x, r (r x) = x) (hc : r c = c)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (hrail : ∀ i ≤ n, ∀ y, y ≠ c → G.Adj (f i) y →
      (0 < i ∧ f (i - 1) = y) ∨ (i < n ∧ f (i + 1) = y)) :
    TreeCardMap G H c (r.trans p) := by
  have he (i : ℕ) (hi' : i ≤ n) (y : V) (hy : y ≠ c) (h : G.Adj (f i) y) :
      G.Adj (r (f i)) (r y) := by
    rcases hrail i hi' y hy h with ⟨h₁,rfl⟩|⟨h₂,rfl⟩
    · have ht := (treeMirror_step hr hadj (i - 1) (by omega)).symm
      rwa [Nat.sub_add_cancel h₁] at ht
    · exact treeMirror_step hr hadj i h₂
  have hmove (x y : V) (h₁ : x ≠ c) (h₂ : y ≠ c) (e : G.Adj x y) : G.Adj (r x) (r y) := by
    by_cases h : ∃ i ≤ n, f i = x
    · obtain ⟨i,hi',rfl⟩ := h
      exact he i hi' y h₂ e
    by_cases k : ∃ i ≤ n, f i = y
    · obtain ⟨i,hi',rfl⟩ := k
      exact (he i hi' x h₁ e.symm).symm
    push Not at h k
    rwa [hx _ h, hx _ k]
  have hrn (x : V) (h : x ≠ c) : r x ≠ c := fun e => h (r.injective (e.trans hc.symm))
  intro x y h₁ h₂
  rw [Equiv.trans_apply, Equiv.trans_apply, ← hp _ _ (hrn _ h₁) (hrn _ h₂)]
  exact ⟨hmove x y h₁ h₂, fun e => by
    simpa only [hi] using hmove _ _ (hrn _ h₁) (hrn _ h₂) e⟩

end GraphReconstructionDeckAndAlgebraicSystems
