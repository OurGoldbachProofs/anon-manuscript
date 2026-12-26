import TwistCompatibility.Genus2.Family.ParityProduct

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule LinearMap
local notation "𝔹" => ZMod 2
variable (d : ℤ) (S : Finset ℕ)

abbrev placesAt := fun p : ↥S => signature d p.val

theorem single_place {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) (a : ℕ) :
    (∑ p : ↥S, if p.val = q then a else 0) = a := by
  let i : ↥S := ⟨q,hq⟩
  have he (p : ↥S) : p.val = q ↔ p = i := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

theorem total_width (h₀ : 0 ∈ S) (h₂ : 2 ∈ S) :
    (∑ p, (placesAt d S p).h) = S.card * 4 := by
  have ht (p : ↥S) :
      (placesAt d S p).h + (if p.val = 0 then 2 else 0) =
        4 + if p.val = 2 then 2 else 0 := by
    simp only [placesAt,signature]
    split_ifs <;> simp [Place.h]
    omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => ht p)
  simp only [Finset.sum_add_distrib,single_place h₀,single_place h₂,Finset.sum_const,
    smul_eq_mul,Finset.card_univ,Fintype.card_coe] at h
  omega

theorem total_plane (h₀ : 0 ∈ S) (h₃ : 3 ∈ S) :
    Even (∑ p, ((placesAt d S p).h / 2 + (placesAt d S p).e)) := by
  let t := fun p : ↥S => (placesAt d S p).h / 2 + (placesAt d S p).e
  have ht (p : ↥S) : t p + (if p.val = 0 then 1 else 0) =
      2*((t p + (if p.val = 0 then 1 else 0))/2) + (if p.val = 3 then 1 else 0) := by
    simp only [t,placesAt,signature]
    split_ifs <;> simp only [Place.h,Place.e] <;> (try split_ifs) <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => ht p)
  conv_rhs at h => rw [Finset.sum_add_distrib,single_place h₃,← Finset.mul_sum]
  conv_lhs at h => rw [Finset.sum_add_distrib,single_place h₀]
  change Even (∑ p, t p)
  rw [Nat.even_iff]
  omega

theorem source_width :
    finrank 𝔹 (Restricted ↥S × Restricted ↥S) = S.card * 4 := by
  rw [finrank_prod]
  have ht : finrank 𝔹 (Restricted ↥S) = S.card * 2 := by
    rw [finrank_pi_fintype]
    simp
  omega

def matrixOn :=
  descentMap (placesAt d S) (fun p j k => digit p.val j.val k)

theorem image_preimage :
    ker (matrixOn d S) = (productSpace (placesAt d S) Place.L).comap (imageMap d S) := by
  ext x
  rw [mem_ker,mem_comap,productSpace,mem_pi,funext_iff]
  simp only [Set.mem_univ,forall_const]
  apply forall_congr'
  intro p
  exact Submodule.Quotient.mk_eq_zero (allowed (placesAt d S p))

theorem matrix_rank (hi : Function.Injective (imageMap d S)) :
    finrank 𝔹 (ker (matrixOn d S)) =
      finrank 𝔹 (LinearMap.range (imageMap d S) ⊓ productSpace (placesAt d S) Place.L :
        Submodule 𝔹 (Ambient (placesAt d S))) := by
  have h := restrictedRank (imageMap d S) (ker (matrixOn d S))
  rw [ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,add_zero, image_preimage,map_comap_eq] at h
  rw [image_preimage]
  exact h.symm

theorem retained_good {d : ℤ} (hd : FreshTwist d) (hn : d.natAbs ≠ 1) :
    (∀ p ∈ [0,2,3,5,61], p ∈ retained d d.natAbs.minFac) ∧
    (∀ p ∈ retained d d.natAbs.minFac, p = 0 ∨ p.Prime) := by
  have hp := Nat.minFac_prime hn
  have hx : d.natAbs.minFac ∉ [0,2,3,5,11,61] := by
    intro hm
    exact hd.2 _ ((List.mem_cons.mp hm).resolve_left hp.ne_zero) (Nat.minFac_dvd _)
  constructor
  · intro p hm
    have h : p ∈ [0,2,3,5,11,61] := by simp at hm ⊢; tauto
    exact Finset.mem_erase.mpr ⟨fun he => hx (he ▸ h),
      Finset.mem_union_left _ (by simpa using h)⟩
  intro p hm
  rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hm) with h|h
  · exact (show ∀ x ∈ ({0,2,3,5,11,61} : Finset ℕ), x = 0 ∨ x.Prime by decide) p h
  exact .inr (Nat.prime_of_mem_primeFactors h)

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
