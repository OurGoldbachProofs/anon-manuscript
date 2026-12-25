import TwistCompatibility.Genus2.Family.Unbounded
import TwistCompatibility.Genus2.Family.IntegerTwists

noncomputable section
namespace TwistCompatibility.Genus2.Family

open Module LinearMap Finset
open Curves.CurveH (digit)

local notation "𝔹" => ZMod 2

def oldPlaces (L : Finset ℕ) : Finset ℕ :=
  {0,2} ∪ (height L - 1).primeFactors ∪ (height L + 1).primeFactors

def places (L : Finset ℕ) (d : ℤ) := oldPlaces L ∪ d.natAbs.primeFactors

theorem old_zero (L : Finset ℕ) : 0 ∈ oldPlaces L := by simp [oldPlaces]
theorem old_two (L : Finset ℕ) : 2 ∈ oldPlaces L := by simp [oldPlaces]

theorem selected {L : Finset ℕ} (h : Primes L) : L ⊆ oldPlaces L := by
  intro p hp
  have ht := height_gt h
  exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr
    ⟨(h p hp).1,collision h hp,by omega⟩))

def width (p : ℕ) : ℕ := if p = 0 then 1 else if p = 2 then 3 else 2

theorem widths (S : Finset ℕ) (hr : 0 ∈ S) (hd : 2 ∈ S) :
    ∑ p ∈ S, width p = S.card * 2 := by
  have h (p : ℕ) : width p + (if p = 0 then 1 else 0) = 2 + (if p = 2 then 1 else 0) := by
    unfold width
    split_ifs <;> omega
  have hv := Finset.sum_congr (s₁ := S) rfl (fun p _ => h p)
  simp [Finset.sum_add_distrib,hr,hd] at hv
  exact hv

/-- Old-prime and twist generators have one independent four-coordinate vector each.
The index zero denotes the sign generator. -/
abbrev Global (S : Finset ℕ) := ↥S → V

def fixedInjection (S : Finset ℕ) : (↥S → Pair) →ₗ[𝔹] Global S where
  toFun x j := generators (x j)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def fixedGlobal (S : Finset ℕ) := LinearMap.range (fixedInjection S)

theorem fixed_dimension (S : Finset ℕ) (hr : 0 ∈ S) (hd : 2 ∈ S) :
    finrank 𝔹 (fixedGlobal S) = ∑ p ∈ S, width p := by
  have hi : Function.Injective (fixedInjection S) := by
    intro x y he
    exact funext fun j => generators_injective (congrFun he j)
  rw [fixedGlobal, LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype, widths S hr hd]
  simp [Pair]

def component (p j i : ℕ) : 𝔹 :=
  digit p j (if p = 0 ∨ p = 2 then i else 1-i)

def localization (S : Finset ℕ) (p : ℕ) : Global S →ₗ[𝔹] Fiber (width p) where
  toFun x i := ∑ j : ↥S, component p j.val i.val • x j
  map_add' x y := by ext i; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem fixed_image (S : Finset ℕ) (p : ℕ) :
    (fixedGlobal S).map (localization S p) ≤ plane (width p) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [plane_iff]
  intro i
  change (∑ j : ↥S, component p j.val i.val • generators (x j)) ∈ B
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (show generators (x j) ∈ B from ⟨_,rfl⟩)

abbrev LocalData := ∀ p : ℕ, Submodule 𝔹 (Fiber (width p))

def systemDimension (S : Finset ℕ) (M : LocalData) :=
  finrank 𝔹 (Sel (localization S) M S)

theorem system_estimate (S : Finset ℕ) (hr : 0 ∈ S) (hd : 2 ∈ S)
    (M : LocalData) (ha : ∀ p ∈ S, Admissible (M p)) :
    ∑ p ∈ S, surplus (M p) ≤ systemDimension S M :=
  (global_surplus (localization S) M S (fixedGlobal S) (fixed_dimension S hr hd)
    ha (fun p _ => fixed_image S p)).trans (Submodule.finrank_mono inf_le_left)

end TwistCompatibility.Genus2.Family
