import SerreUniformitySiegelAndNonSplitCartan.SusDSignature

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]

theorem fixed_total (S : Subgroup G) (hs : ∀ x : X, S ≤ stabilizer G x)
    (hf : ∀ g ∉ S, Nat.card (fixedBy X g) = 2) :
    Nat.card X + 2 * S.index = Nat.card (orbitRel.Quotient G X) * S.index + 2 := by
  classical
  let := Fintype.ofFinite G
  have e := Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup G X)
  rw [Nat.card_sigma,Nat.card_prod] at e
  have E : ∀ g ∈ S, Nat.card (fixedBy X g) = Nat.card X := by
    intro g hg
    have eq : fixedBy X g = Set.univ := Set.eq_univ_of_forall (fun x => hs x hg)
    rw [eq]
    exact Nat.card_congr (Equiv.Set.univ X)
  have aux : (∑ g : G, Nat.card (fixedBy X g)) + Nat.card S * 2 =
      Nat.card S * Nat.card X + Nat.card G * 2 := by
    have es : ∑ g : G, (if g ∈ S then (1:ℕ) else 0) = Nat.card S := by
      simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [← es, Finset.sum_mul, Finset.sum_mul, Nat.card_eq_fintype_card (α := G),
      ← Nat.nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by
      by_cases hg : g ∈ S
      · simp [hg,E _ hg]
      · simp [hg,hf _ hg]
  rw [e,← S.card_mul_index] at aux
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := S))
  rw [add_comm]
  nlinarith only [aux]

theorem orbit_sum (S : Subgroup G) (hs : ∀ x : X, S ≤ stabilizer G x)
    (hf : ∀ g ∉ S, Nat.card (fixedBy X g) = 2) (hn : 60 < S.index) :
    ∃ x : X, (stabilizer G x).index ≤ 60 := by
  classical
  let Ω := orbitRel.Quotient G X
  let := Fintype.ofFinite Ω
  let d : Ω → ℕ := fun w => (stabilizer G w.out).index
  have hd : ∀ w, d w ∣ S.index := fun w =>
    ⟨_,(Subgroup.relIndex_mul_index (hs w.out)).symm.trans (mul_comm _ _)⟩
  have he : ∑ w, d w = Nat.card X := by
    rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G X),Nat.card_sigma]
    rfl
  have ht : (∑ w, (S.index - d w)) + 2 = 2 * S.index := by
    rw [show (∑ w, (S.index - d w)) =
        (∑ _w : Ω, S.index) - ∑ w, d w from Finset.sum_tsub_distrib (f := fun _ : Ω => S.index) (g := d) Finset.univ
        (fun w _ => Nat.le_of_dvd (by omega) (hd w)), he,
        Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
    have eq := fixed_total S hs hf
    change Nat.card X + 2 * S.index = Nat.card Ω * S.index + 2 at eq
    omega
  obtain ⟨a,ha,hsmall⟩ := short_orbit hn (Finset.univ.toList.map d)
    (fun a h => by obtain ⟨w,_,rfl⟩ := List.mem_map.mp h; exact hd w)
    (by simpa [List.map_map,Function.comp_def] using ht)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨w.out,hsmall⟩

end SerreUniformitySiegelAndNonSplitCartan
