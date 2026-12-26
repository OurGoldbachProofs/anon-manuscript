import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ModularTorus.ActiveCoordinates
open Finset
open scoped Classical

variable (K : Type) [Field K] [Fintype K]

/-- Only the first value is chosen. The second is one minus it. -/
def pair := (univ : Finset K) \ {0,1}

/-- Choose the first two values. The third must be one minus their sum. -/
def triple := ((univ.erase (0:K)) ×ˢ (univ.erase (0:K))).filter
  (fun x => x.1 + x.2 ≠ 1)

theorem pair_iff (x : K) : x ∈ pair K ↔ x ≠ 0 ∧ 1-x ≠ 0 := by
  simp [pair, sub_eq_zero, ne_comm, not_or]

theorem triple_iff (x y : K) :
    (x,y) ∈ triple K ↔ (x ≠ 0 ∧ y ≠ 0) ∧ 1-(x+y) ≠ 0 := by
  simp [triple, sub_eq_zero, ne_comm]

theorem count_pair : (pair K).card = Fintype.card K - 2 := by
  unfold pair
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  simp

theorem count_triple :
    (triple K).card = (Fintype.card K - 1)^2 - (Fintype.card K - 2) := by
  let g : K → K × K := fun x => (x,1-x)
  let U := (univ.erase (0:K)) ×ˢ (univ.erase (0:K))
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have he : U.filter (fun z => z.1 + z.2 = 1) = (pair K).image g := by
    ext ⟨x,y⟩
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h,hxy⟩
      simp only [U,mem_product, mem_erase, mem_univ, and_true] at h
      change x+y = 1 at hxy
      have e : 1-x = y := by rw [← hxy, add_sub_cancel_left]
      exact ⟨x,(pair_iff K x).mpr ⟨h.1,e.symm ▸ h.2⟩,Prod.ext rfl e⟩
    · rintro ⟨w,hw,hh⟩
      rw [← hh]
      have ⟨ha,hb⟩ := (pair_iff K w).mp hw
      simp [U,g,ha,hb]
  change (U.filter fun z => ¬ z.1 + z.2 = 1).card = _
  have hdiff : (U.filter fun z => ¬ z.1 + z.2 = 1) = U \ (U.filter fun z => z.1 + z.2 = 1) := by
    ext z
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hdiff, card_sdiff_of_subset (filter_subset _ _), he,
    card_image_of_injective _ hg, count_pair]
  simp [U,card_erase_of_mem, pow_two]

def supports (n k : ℕ) := powersetCard k (univ : Finset (Fin n))

theorem support_count (n k : ℕ) : (supports n k).card = n.choose k := by
  simp [supports,card_powersetCard]

/-- Disjoint cases with two or one active labels. -/
def two (m l : ℕ) :=
  ((supports m 2) ×ˢ pair K).disjSum
    ((univ : Finset (Fin m × Fin l)) ×ˢ univ.erase (0:K))

/-- Disjoint cases with three, two, or one active labels. -/
def three (m l : ℕ) :=
  ((supports m 3) ×ˢ triple K).disjSum
    (((supports m 2 ×ˢ (univ : Finset (Fin l))) ×ˢ (pair K ×ˢ univ.erase (0:K))).disjSum
    (((univ : Finset (Fin m)) ×ˢ supports l 2) ×ˢ
      (univ.erase (0:K) ×ˢ univ.erase (0:K))))

theorem two_exact (m l : ℕ) :
    (two K m l).card = (Fintype.card K - 2)*m.choose 2 + (Fintype.card K - 1)*m*l := by
  simp [two, support_count, count_pair, card_erase_of_mem]
  ring

theorem three_exact (m l : ℕ) :
    (three K m l).card =
      ((Fintype.card K - 1)^2 - (Fintype.card K - 2))*m.choose 3 +
      (Fintype.card K - 2)*(Fintype.card K - 1)*m.choose 2*l +
      (Fintype.card K - 1)^2*m*l.choose 2 := by
  simp [three, support_count, count_pair, count_triple, card_erase_of_mem]
  ring

theorem cubic_coefficient (q : ℕ) (hq : 2 ≤ q) :
    q*((q-1)^2 - (q-2)) = (q-1)^3 + 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2+a-1 = 1+a by omega,show 2+a-2 = a by omega,
    show (1+a)^2-a = 1+a+a^2 by rw [add_sq]; omega]
  ring

end ModularTorus.ActiveCoordinates
