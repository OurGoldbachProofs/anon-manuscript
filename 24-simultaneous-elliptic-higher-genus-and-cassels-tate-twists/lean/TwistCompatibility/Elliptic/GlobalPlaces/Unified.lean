import TwistCompatibility.Elliptic.GlobalPlaces.Four

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

/-- The local assertions concern points over the completions. The product
formula compares arbitrary integer representatives of nonzero square classes. -/
theorem all_places {h k : ℤ} (s : Distinct h k) :
    (∀ a b : F, (a,b) ∈ Set.range (realMap h k) ↔ realTest (realRow h k) a b = 0) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime],
      (∀ z, z ∈ localImage p h k ↔ criterion p h k z) ∧
      (∀ z ∈ localImage p h k, ∀ w ∈ localImage p h k,
        z ^^^ w ∈ localImage p h k ∧ cross p z w = 0)) ∧
    (∃ (j : Fin 56) (r : Fin 4), ∀ a b c : DyadicPadic.Cl2,
      (a,b,c) ∈ Set.range (DyadicPadic.kummerMap2 h k) ↔ a+b+c = 0 ∧
        DyadicPadic.packed (DyadicPadic.order h k (a,b)) ∈ Dyadic.layer j (2*r.val+1)) ∧
    (∀ (S : Finset ℕ) (a b : ℤ), a ≠ 0 → b ≠ 0 → Covers S a → Covers S b →
      symbolSign (signBit a * signBit b) * symbolSign (atTwo a b) *
        ∏ p ∈ S, symbolSign (atOdd p a b) = 1) :=
  ⟨real_iff s,fun p _ => ⟨finite_iff s p,fun _ hz _ hw =>
    ⟨image_xor s hz hw,image_orthogonal s hz hw⟩⟩,
    DyadicPadic.classification (s.cast 2),fun _ _ _ => product_formula⟩

theorem odd_membership {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {h k : ℤ} (s : Distinct h k) (x : Pair) :
    localPair p x ∈ localImage p h k ↔
      let a := Odd.cl (x.1 : ℚ_[p])
      let b := Odd.cl (x.2 : ℚ_[p])
      Odd.Hit (h : ℚ_[p]) k a b (a+b) := by
  rw [finite_iff s,criterion,ite_eq_right hp,localPair_odd hp]
  have hi : ∀ a b f g, packOdd a b = packOdd f g → a = f ∧ b = g := by decide +kernel
  constructor
  · rintro ⟨a,b,m,e⟩
    obtain ⟨rfl,rfl⟩ := hi _ _ _ _ e
    exact m
  exact fun hm => ⟨_,_,hm,rfl⟩

theorem two_membership {h k : ℤ} (s : Distinct h k) (x : Pair) :
    localPair 2 x ∈ localImage 2 h k ↔
      let a := DyadicPadic.cl2 x.1
      let b := DyadicPadic.cl2 x.2
      DyadicPadic.Hit h k a b (a+b) := by
  rw [finite_iff s,criterion,ite_eq_left rfl,localPair_two]
  constructor
  · rintro ⟨a,b,m,e⟩
    obtain ⟨rfl,rfl⟩ := DyadicPadic.pack_inj _ _ _ _ e
    exact m
  exact fun hm => ⟨_,_,hm,rfl⟩

end TwistCompatibility.Elliptic.GlobalPlaces
