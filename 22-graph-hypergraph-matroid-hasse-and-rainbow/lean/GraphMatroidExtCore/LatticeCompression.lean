import Mathlib.Data.SetLike.Fintype
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith

namespace GraphMatroidExt
open MulAction Finset
open scoped Classical

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

theorem actionMultiple (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (h : ∀ (x : X) (a : G), a • x = x → a = 1) : Nat.card G ∣ Nat.card X := by
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_sigma]
  apply dvd_sum
  intro i _
  let x := Quotient.out i
  have hs : stabilizer G x = ⊥ := eq_bot_iff.mpr fun a ha => h x a ha
  have hc := (stabilizer G x).card_eq_card_quotient_mul_card_subgroup
  rw [Subgroup.card_eq_one.mpr hs, mul_one] at hc
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), ← hc]

abbrev FreePart (G X : Type*) [Group G] [MulAction G X] :=
  {x : X // stabilizer G x = ⊥}

theorem freeMass (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X] :
    Nat.card G ∣ Nat.card (FreePart G X) := by
  let act (g : G) (x : FreePart G X) : FreePart G X :=
    ⟨g • x.val, by rw [stabilizer_smul_eq_stabilizer_map_conj, x.property, Subgroup.map_bot]⟩
  let _ : MulAction G (FreePart G X) := {
    smul := act
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun a b x => Subtype.ext (mul_smul a b x.val) }
  apply actionMultiple
  intro x g h
  have hg : g ∈ stabilizer G x.val := congrArg Subtype.val h
  rw [x.property] at hg
  exact hg

variable (X)
noncomputable def mass (K : Subgroup G) : ℤ :=
  Nat.card {x : X // stabilizer G x = K}

noncomputable def mark (H : Subgroup G) : ℤ :=
  Nat.card {x : X // H ≤ stabilizer G x}

noncomputable local instance subF (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) := Fintype.ofFinite _
noncomputable local instance subL (G : Type*) [Group G] [Finite G] : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder

theorem markSum (H : Subgroup G) :
    mark X H = ∑ K ∈ Ici H, mass X K := by
  let _ := Fintype.ofFinite X
  have hc (P : X → Prop) :
      (Nat.card {x // P x} : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold mark mass
  simp_rw [hc]
  rw [sum_comm (s := Ici H)]
  refine sum_congr rfl fun x _ => ?_
  simp [@eq_comm _ (stabilizer G x)]

theorem recoverStabilizer (K : Subgroup G) :
    mass X K = ∑ H ∈ Ici K, IncidenceAlgebra.mu ℤ K H * mark X H :=
  IncidenceAlgebra.moebius_inversion_top (mass X) (mark X) (markSum X) K

theorem latticeCompression (G : Type*) [Group G] [Finite G] [MulAction G X] :
    ∃ k : ℕ, (Nat.card X : ℤ) +
      (∑ H ∈ univ.erase (⊥ : Subgroup G), IncidenceAlgebra.mu ℤ ⊥ H * mark X H) =
        Nat.card G * (k : ℤ) := by
  obtain ⟨k,hk⟩ := freeMass G X
  refine ⟨k, ?_⟩
  have h := recoverStabilizer X (⊥ : Subgroup G)
  rw [Ici_bot, ← add_sum_erase _ _ (mem_univ ⊥)] at h
  have h0 : mark X (⊥ : Subgroup G) = Nat.card X := by simp [mark]
  have h1 : mass X (⊥ : Subgroup G) = Nat.card G * (k : ℤ) := by
    change (Nat.card (FreePart G X) : ℤ) = _
    rw [hk, Nat.cast_mul]
  simpa [h1,h0] using h.symm

theorem lineCompression (E : Subgroup G) (lines : Finset (Subgroup G)) (p : ℕ)
    (size : ∀ K : Subgroup G,
      ((lines.filter (· ≤ K)).card : ℤ) =
      (if K = ⊥ then 0 else 1) + (if E ≤ K then (p : ℤ) else 0)) :
    ∃ k : ℕ, (Nat.card X : ℤ) =
      (∑ H ∈ lines, mark X H) - p * mark X E + Nat.card G * (k : ℤ) := by
  obtain ⟨k,hk⟩ := freeMass G X
  refine ⟨k, ?_⟩
  let _ := Fintype.ofFinite X
  have hc (P : X → Prop) :
      (Nat.card {x // P x} : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (Nat.card G : ℤ) * k = Nat.card (FreePart G X) := by rw [hk, Nat.cast_mul]
  have hu : (Nat.card X : ℤ) = ∑ _x : X, (1 : ℤ) := by simp [Nat.card_eq_fintype_card]
  rw [he,hu]
  unfold mark FreePart
  simp_rw [hc]
  rw [sum_comm (s := lines), mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole, size]
  split_ifs <;> simp

end GraphMatroidExt
