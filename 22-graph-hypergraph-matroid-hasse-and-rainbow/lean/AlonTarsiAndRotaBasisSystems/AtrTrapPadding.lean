import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Deleting a padding row and common dummy vectors

The last row can be arbitrary. The common entries in the other rows have to
occupy distinct columns. Exactly one column survives intact, and all others
are short by one original occurrence. A cyclic array of standard bases realizes
these counts over every field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Padding


variable {J K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [DecidableEq J] [Fintype J]

/-- Index `d` marks the extra row and the new position in each original row. -/
def originals (d : J) : Finset J := Finset.univ.erase d

def retained (d : J) (σ : J → Equiv.Perm J) (j : J) : Finset J :=
  (originals d).filter fun i => σ i j ≠ d

def gaps (d : J) (σ : J → Equiv.Perm J) : Finset J :=
  (originals d).image fun i => (σ i).symm d

theorem original_iff {d i : J} : i ∈ originals d ↔ i ≠ d := by simp [originals]

theorem original_card (d : J) : (originals d).card = Fintype.card J - 1 :=
  (Finset.card_erase_of_mem (Finset.mem_univ d)).trans (congrArg (· - 1) Finset.card_univ)

theorem placements {d : J} {σ : J → Equiv.Perm J} {B : J → J → V} {u : V}
    (h : ∀ i, i ≠ d → B i d = u)
    (hc : ∀ j, LinearIndependent K (fun i => B i (σ i j))) :
    Set.InjOn (fun i => (σ i).symm d) (originals d) := by
  intro i hi k hk he
  change (σ i).symm d = (σ k).symm d at he
  apply (hc ((σ i).symm d)).injective
  change B i (σ i ((σ i).symm d)) = B k (σ k ((σ i).symm d))
  rw [(σ i).apply_symm_apply, he, (σ k).apply_symm_apply, h i (original_iff.mp hi),
    h k (original_iff.mp hk)]

theorem survivor_count {d : J} {σ : J → Equiv.Perm J} {B : J → J → V} {u : V}
    (h : ∀ i, i ≠ d → B i d = u)
    (hc : ∀ j, LinearIndependent K (fun i => B i (σ i j))) (j : J) :
    (retained d σ j).card =
      if j ∈ gaps d σ then Fintype.card J - 2 else Fintype.card J - 1 := by
  by_cases hj : j ∈ gaps d σ
  · rw [ite_eq_left hj]
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have he : retained d σ ((σ k).symm d) = (originals d).erase k := by
      ext i
      rw [retained, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hi, hn⟩
        exact ⟨fun hie => hn (by rw [hie, Equiv.apply_symm_apply]), hi⟩
      · rintro ⟨hne, hi⟩
        exact ⟨hi, fun hi' =>
          hne (placements h hc hi hk ((σ i).symm_apply_eq.mpr hi'.symm))⟩
    rw [he, Finset.card_erase_of_mem hk, original_card, Nat.sub_sub]
  · rw [ite_eq_right hj]
    have he : retained d σ j = originals d := by
      ext i
      rw [retained, Finset.mem_filter]
      exact ⟨And.left, fun hi => ⟨hi, fun hf =>
        hj (Finset.mem_image.mpr ⟨i, hi, (σ i).symm_apply_eq.mpr hf.symm⟩)⟩⟩
    rw [he, original_card]

/-- The exact deletion profile, without assumptions on the additional row. -/
theorem profile {d : J} {σ : J → Equiv.Perm J} {B : J → J → V} {u : V}
    (h : ∀ i, i ≠ d → B i d = u)
    (hc : ∀ j, LinearIndependent K (fun i => B i (σ i j))) :
    ∃ j₀, ∀ j, (retained d σ j).card =
      if j = j₀ then Fintype.card J - 1 else Fintype.card J - 2 := by
  have hg : (gaps d σ).card = Fintype.card J - 1 :=
    (Finset.card_image_of_injOn (placements h hc)).trans (original_card d)
  have h₁ : (Finset.univ \ gaps d σ).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hg, Finset.card_univ]
    have hp := Fintype.card_pos_iff.mpr (Nonempty.intro d)
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h₁
  refine ⟨j₀, fun j => ?_⟩
  have hm : j ∉ gaps d σ ↔ j = j₀ := by
    simpa using (show j ∈ Finset.univ \ gaps d σ ↔ j ∈ ({j₀} : Finset J) by rw [hj₀])
  rw [survivor_count h hc]
  by_cases hj : j ∈ gaps d σ
  · simp [hj, show j ≠ j₀ from fun he => (hm.mpr he) hj]
  · rw [ite_eq_right hj, ite_eq_left (hm.mp hj)]

/-- Consequently deleting any one column cannot produce the smaller array for rank at least two. -/
theorem delete_fails {d : J} {σ : J → Equiv.Perm J} {B : J → J → V} {u : V}
    (h : ∀ i, i ≠ d → B i d = u) (hn : 3 ≤ Fintype.card J)
    (hc : ∀ j, LinearIndependent K (fun i => B i (σ i j))) (k : J) :
    ∃ j, j ≠ k ∧ (retained d σ j).card < Fintype.card J - 1 := by
  obtain ⟨j₀, hj⟩ := profile h hc
  have hp : 0 < ((originals k).erase j₀).card := by
    by_cases hm : j₀ ∈ originals k
    · rw [Finset.card_erase_of_mem hm, original_card]
      omega
    · rw [Finset.erase_eq_of_notMem hm, original_card]
      omega
  obtain ⟨j, hm⟩ := Finset.card_pos.mp hp
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
  refine ⟨j, original_iff.mp hmem, ?_⟩
  rw [hj, ite_eq_right hne]
  omega

/-- With a common dummy in the last row too, its position identifies the intact column. -/
theorem same_dummy {d : J} {σ : J → Equiv.Perm J} {B : J → J → V} {u : V}
    (h : ∀ i, B i d = u)
    (hc : ∀ j, LinearIndependent K (fun i => B i (σ i j))) :
    (retained d σ ((σ d).symm d)).card = Fintype.card J - 1 := by
  rw [survivor_count (fun i _ => h i) hc]
  have hn : (σ d).symm d ∉ gaps d σ := by
    intro hg
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hg
    apply original_iff.mp hi
    apply (hc ((σ d).symm d)).injective
    change B i (σ i ((σ d).symm d)) = B d (σ d ((σ d).symm d))
    rw [Equiv.apply_symm_apply, ← he, Equiv.apply_symm_apply, h i, h d]
  simp [hn]

/-- Extending a coordinate basis by zero gives the non-dummy standard vectors. -/
def embed (d : J) (v : {i : J // i ≠ d} → K) : J → K :=
  fun j => if h : j ≠ d then v ⟨j, h⟩ else 0

theorem embed_standard (d : J) (i : {i : J // i ≠ d}) :
    embed d (Pi.basisFun K _ i) = Pi.basisFun K J i.val := by
  funext j
  by_cases h : j = d
  · subst j
    simp [embed, Pi.basisFun_apply, i.property.symm]
  · simp [embed, Pi.basisFun_apply, Pi.single_apply, h, Subtype.ext_iff]

/-- Cyclic standard bases give actual padded solutions in all dimensions. -/
theorem cyclic (K : Type*) [Field K] (n : ℕ) (j : ZMod (n+1)) :
    ∃ b : Module.Basis (ZMod (n+1)) K (ZMod (n+1) → K),
      ∀ i, b i = Pi.basisFun K _ (Equiv.addLeft i j) := by
  refine ⟨(Pi.basisFun K _).reindex (Equiv.addRight j).symm, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  rfl

theorem cyclic_example (K : Type*) [Field K] (n : ℕ) :
    ∃ j₀, ∀ j : ZMod (n+1), (retained 0 Equiv.addLeft j).card =
      if j = j₀ then n else n - 1 := by
  have h := profile (d := (0 : ZMod (n+1))) (σ := Equiv.addLeft)
    (K := K) (B := fun _ => Pi.basisFun K _) (u := Pi.basisFun K _ 0)
    (fun _ _ => rfl) (fun j => by
      obtain ⟨b, hb⟩ := cyclic K n j
      rw [← funext hb]
      exact b.linearIndependent)
  simpa [ZMod.card] using h

end Atr.Padding
