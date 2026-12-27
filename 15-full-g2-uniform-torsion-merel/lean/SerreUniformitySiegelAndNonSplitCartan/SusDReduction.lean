import SerreUniformitySiegelAndNonSplitCartan.SusDBurnside
import SerreUniformitySiegelAndNonSplitCartan.SusDField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction

/-- The local tame action input. On the quadratic projective line, S is the scalar
subgroup, non-scalars fix two points and point stabilizers commute. No bound on orbit
lengths, group orders, subgroup indices or the number of orbits is required. -/
def TameOrbit : Prop :=
  ∀ (p : Nat.Primes) (H : Subgroup (ResidualGroup p)), 5 ≤ p.val → ¬p.val ∣ Nat.card H →
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (_ : MulAction H X) (S : Subgroup H),
      (∀ x : X, S ≤ stabilizer H x) ∧
      (∀ g ∉ S, Nat.card (fixedBy X g) = 2) ∧
      ∀ x : X, ∀ g ∈ stabilizer H x, ∀ h ∈ stabilizer H x, g*h = h*g

theorem tame_abelian (ht : TameOrbit) (p : Nat.Primes) (H : Subgroup (ResidualGroup p))
    (hp : 5 ≤ p.val) (hn : ¬p.val ∣ Nat.card H) :
    ∃ J ≤ H, J.relIndex H ≤ 60 ∧ ∀ g ∈ J, ∀ h ∈ J, g*h = h*g := by
  obtain ⟨X,hX,⟨x⟩,ha,S,hs,hf,hc⟩ := ht p H hp hn
  have he : ∃ x : X, (stabilizer H x).index ≤ 60 := by
    by_cases h : 60 < S.index
    · exact orbit_sum S hs hf h
    · exact ⟨x,(Nat.le_of_dvd Subgroup.index_pos (show (stabilizer H x).index ∣ S.index from
        ⟨_, (Subgroup.relIndex_mul_index (hs x)).symm.trans (mul_comm _ _)⟩)).trans
        (Nat.le_of_not_lt h)⟩
  obtain ⟨y,hy⟩ := he
  let B := stabilizer H y
  refine ⟨B.map H.subtype,(Subgroup.map_subtype_le B),?_,?_⟩
  · have h := Subgroup.relIndex_mul_index (Subgroup.map_subtype_le B)
    rw [Subgroup.index_map_subtype B] at h
    rwa [Nat.eq_of_mul_eq_mul_right Subgroup.index_pos h]
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
    rw [← map_mul,← map_mul,hc y g hg h hh]

theorem dicksonReduction (ht : TameOrbit) : DicksonInput := by
  intro p H hp hu
  by_cases h : p.val ∣ Nat.card H
  · exact ⟨H,le_rfl,by rw [Subgroup.relIndex_self]; decide,Or.inl (wild_line h hu)⟩
  obtain ⟨J,hj,hi,hc⟩ := tame_abelian ht p H hp h
  exact ⟨J,hj,hi,abelian_alternative hc⟩

end SerreUniformitySiegelAndNonSplitCartan
