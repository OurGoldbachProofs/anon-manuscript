import BrauerManinLifting.Sieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Campaign
open Finset Window

def valid (X : ℕ) (s : List ℕ) :=
  s.Nodup ∧ ∀ p ∈ s, X < p ∧ p ≤ 2*X ∧ Nat.Prime p

theorem finite_wall (X : ℕ) (s : List ℕ) (h : valid X s) : s.length ≤ X := by
  have sub : s.toFinset ⊆ Ioc X (2*X) := by
    intro q hq
    have a := h.2 q (List.mem_toFinset.mp hq)
    exact mem_Ioc.mpr ⟨a.1,a.2.1⟩
  have t := card_le_card sub
  rw [Nat.card_Ioc,List.toFinset_card_of_nodup h.1] at t
  omega

/-- A different field, exclusion set and conjugacy selection are allowed
after every history. New primes are prepended in reverse time order. -/
theorem extend (X b : ℕ) (good : List ℕ → Prop) (s : List ℕ) (h : valid X s)
    (N n : ℕ) (C : ℕ → Prop) (δ : ℝ)
    (avoid : ∀ q ∈ s, q ∣ N) (step : ∀ q, X < q → q ≤ 2*X → q.Prime → ¬ q ∣ N →
      C q → good (q::s))
    (hx : 2 ≤ X) (pos : 0 < δ) (large : (1000*(n:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ))
    (count : (b:ℝ) ≤ δ * X / (2 * Real.log (2*X:ℝ))) (data : Endpoints N n X δ C) :
    b ≤ (interval N C X).card ∧
    ∀ q ∈ interval N C X, valid X (q::s) ∧ good (q::s) := by
  refine ⟨by exact_mod_cast count.trans (lower N n X δ C hx pos large data),?_⟩
  intro q hq
  obtain ⟨l,r,p,f,c⟩ := (member _ _ _ _).mp hq
  refine ⟨⟨List.nodup_cons.mpr ⟨fun t => f (avoid q t),h.1⟩,?_⟩,step q l r p f c⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact ⟨l,r,p⟩
  exact h.2 a m

theorem paths (X b k : ℕ) (good : List ℕ → Prop) (base : good [])
    (next : List ℕ → Finset ℕ)
    (step : ∀ s, s.length < k → valid X s → good s →
      b ≤ (next s).card ∧ ∀ q ∈ next s, valid X (q::s) ∧ good (q::s)) :
    ∃ T : Finset (List ℕ), b^k ≤ T.card ∧
      ∀ s ∈ T, s.length = k ∧ valid X s ∧ good s := by
  induction k with
  | zero => exact ⟨{[]},by simp,by simp [valid,base]⟩
  | succ k ih =>
    obtain ⟨T,card,m⟩ := ih (fun s l => step s (by omega))
    let U := fun s => (next s).image (fun q => q::s)
    have dis : (↑T : Set (List ℕ)).PairwiseDisjoint U := by
      intro s _ t _ ne
      apply disjoint_left.mpr
      intro v hv ht
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      obtain ⟨q,_,e⟩ := mem_image.mp ht
      exact ne (List.cons.inj e).2.symm
    refine ⟨T.biUnion U,?_,?_⟩
    · rw [card_biUnion dis,pow_succ]
      apply (Nat.mul_le_mul_right b card).trans
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro s hs
      obtain ⟨l,v,g⟩ := m s hs
      unfold U
      rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).1)]
      exact (step s (by omega) v g).1
    intro w hw
    obtain ⟨s,hs,hu⟩ := mem_biUnion.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨l,v,g⟩ := m s hs
    exact ⟨by simp [l],(step s (by omega) v g).2 p hp⟩

/-- The input is an individual normalized Frobenius bound. -/
theorem frobenius {G : Type} [Group G] [Fintype G] {N X : ℕ}
    {C : Finset G} {test : ℕ → Prop} (gm : GrenieMolteni G C test N X)
    (large : (1000*(Fintype.card G:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ)) :
    (C.card:ℝ) / Fintype.card G * X / (2 * Real.log (2*X:ℝ)) ≤ (interval N test X).card := by
  have h := card_pos.mpr gm.occupied
  exact lower _ _ _ _ _ gm.large (by positivity) large gm.estimate

end Campaign

end BrauerManinLifting
