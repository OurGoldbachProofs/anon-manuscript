import GaloisEmbeddingAndMassey.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey
namespace Campaign
open Finset Window

def valid (X H : ℕ) (s : List ℕ) :=
  s.Nodup ∧ ∀ p ∈ s, X < p ∧ p ≤ X+H ∧ Nat.Prime p

theorem finite_wall (X H : ℕ) (s : List ℕ) (h : valid X H s) : s.length ≤ H := by
  have sub : s.toFinset ⊆ Ioc X (X+H) := by
    intro q hq
    have a := h.2 q (List.mem_toFinset.mp hq)
    exact mem_Ioc.mpr ⟨a.1,a.2.1⟩
  have t := card_le_card sub
  rw [Nat.card_Ioc,List.toFinset_card_of_nodup h.1] at t
  omega

/-- A different field, exclusion set and conjugacy selection are allowed
after every history. New primes are prepended in reverse time order. -/
theorem extend (X H b : ℕ) (good : List ℕ → Prop) (s : List ℕ) (h : valid X H s)
    (N n : ℕ) (C : ℕ → Prop) (δ : ℝ)
    (avoid : ∀ q ∈ s, q ∣ N) (step : ∀ q, X < q → q ≤ X+H → q.Prime → ¬ q ∣ N →
      C q → good (q::s))
    (hx : 2 ≤ X) (pos : 0 < δ) (large : 400 * n * Real.sqrt X * height N X ^ 2 ≤ (H:ℝ))
    (count : (b:ℝ) ≤ δ * H / (2 * Real.log ((X:ℝ)+H))) (data : Endpoints N n X H δ C) :
    b ≤ (interval N C X H).card ∧
    ∀ q ∈ interval N C X H, valid X H (q::s) ∧ good (q::s) := by
  refine ⟨by exact_mod_cast count.trans (lower N n X H δ C hx pos large data),?_⟩
  intro q hq
  obtain ⟨l,r,p,f,c⟩ := (member _ _ _ _ _).mp hq
  refine ⟨⟨List.nodup_cons.mpr ⟨fun t => f (avoid q t),h.1⟩,?_⟩,step q l r p f c⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact ⟨l,r,p⟩
  exact h.2 a m

theorem paths (X H b k : ℕ) (good : List ℕ → Prop) (base : good [])
    (next : List ℕ → Finset ℕ)
    (step : ∀ s, s.length < k → valid X H s → good s →
      b ≤ (next s).card ∧ ∀ q ∈ next s, valid X H (q::s) ∧ good (q::s)) :
    ∃ T : Finset (List ℕ), b^k ≤ T.card ∧
      ∀ s ∈ T, s.length = k ∧ valid X H s ∧ good s := by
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


theorem product_bound {X H : ℕ} {s : List ℕ} (h : valid X H s) :
    s.prod ≤ (X + H)^s.length := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    apply Nat.mul_le_mul (h.2 p (by simp)).2.1
    exact ih ⟨(List.nodup_cons.mp h.1).2,fun q a => h.2 q (List.mem_cons_of_mem _ a)⟩

end Campaign
end GaloisEmbeddingAndMassey
