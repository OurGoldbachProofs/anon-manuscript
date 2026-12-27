module
public import InterlacingAndEntropy.EntropyCover
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {Ω I α : Type} [Fintype Ω] (P : Law Ω) (X : Ω → I → α)

theorem han_local (s : Finset I) :
    ((#s - 1 : ℕ) : ℝ) * H P (proj s X) ≤ ∑ i ∈ s, H P (proj (s.erase i) X) := by
  have h := han P (proj s X)
  rw [Fintype.card_coe] at h
  refine h.trans_eq ?_
  rw [sum_subtype s (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => H_congr P _ _ ?_
  intro w v
  rw [same_proj, same_proj]
  let _ : DecidableEq s := fun _ _ => Classical.propDecidable _
  constructor
  · intro hv j hj
    obtain ⟨hne, hs⟩ := mem_erase.mp hj
    exact hv ⟨j, hs⟩ (mem_erase.mpr ⟨fun he => hne (congrArg Subtype.val he), mem_univ _⟩)
  · intro hv j hj
    exact hv j (mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 (Subtype.ext he), j.prop⟩)

theorem han_step (s : Finset I) (k : ℕ) :
    k * (∑ t ∈ powersetCard (k+1) s, H P (proj t X)) ≤
    ((#s - k : ℕ) : ℝ) * ∑ t ∈ powersetCard k s, H P (proj t X) := by
  let V := Σ _ : Finset I, I
  let F := (powersetCard (k+1) s).sigma (fun t => t)
  let G := (powersetCard k s).sigma (fun t => s \ t)
  let f : V → V := fun a => ⟨a.1.erase a.2, a.2⟩
  let g : V → V := fun a => ⟨insert a.2 a.1, a.2⟩
  calc
    _ ≤ ∑ a ∈ F, H P (proj (a.1.erase a.2) X) := by
      rw [mul_sum, sum_sigma]
      apply sum_le_sum
      intro t ht
      simpa [(mem_powersetCard.mp ht).2] using han_local P X t
    _ = ∑ a ∈ G, H P (proj a.1 X) := by
      apply sum_bij' (fun a _ => f a) (fun a _ => g a)
      · rintro ⟨t,i⟩ h
        obtain ⟨ht, hi⟩ := mem_sigma.mp h
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hsub,
          by simpa [hcard] using card_erase_of_mem hi⟩, mem_sdiff.mpr ⟨hsub hi, notMem_erase _ _⟩⟩
      · rintro ⟨t,i⟩ h
        obtain ⟨ht, hi⟩ := mem_sigma.mp h
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
        obtain ⟨his, hit⟩ := mem_sdiff.mp hi
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset his hsub,
          (card_insert_of_notMem hit).trans (congrArg Nat.succ hcard)⟩, mem_insert_self _ _⟩
      · rintro ⟨t,i⟩ h
        exact Sigma.ext (insert_erase (mem_sigma.mp h).2) (by simp [f, g])
      · rintro ⟨t,i⟩ h
        exact Sigma.ext (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2) (by simp [f, g])
      · exact fun _ _ => rfl
    _ = _ := by
      rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
      simp [card_sdiff_of_subset hsub, hcard]

theorem loomis_whitney [Fintype I] (S : Finset (I → α)) (hd : 2 ≤ Fintype.card I) :
    #S ^ (Fintype.card I - 1) ≤ ∏ i : I, #(shadow S (univ.erase i)) := by
  refine box S (fun i => univ.erase i) _ ?_ (by omega)
  intro i
  have h : (univ.filter fun j : I => i ∈ (univ : Finset I).erase j) = univ.erase i := by
    ext j
    simp [ne_comm]
  rw [h, card_erase_of_mem (mem_univ _), card_univ]

end InterlacingAndEntropy.Entropy
