import EquivariantIwasawaTwists.ShortWindow
import EquivariantIwasawaTwists.Accounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Campaign
open Finset

/-- An injective localization into a product of Frobenius fixed spaces
on the invariants suffices, even for actions in defining characteristic. -/
theorem descend {p : ℕ} [Fact p.Prime] {G S T : Type} [Group G] [Finite S]
    [Zero S] [MulAction G S] [Zero T] (pg : IsPGroup p G)
    (fixed : (0:S) ∈ MulAction.fixedPoints G S)
    (size : (∃ a : S, a ≠ 0) → p ∣ Nat.card S)
    (loc : S → T) (ker : ∀ s ∈ MulAction.fixedPoints G S, loc s = 0 → s = 0)
    (no : ∀ s ∈ MulAction.fixedPoints G S, loc s = 0) :
    ∀ s : S, s = 0 := by
  intro s
  by_contra ne
  obtain ⟨v,hv,nz⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S (size ⟨s,ne⟩) fixed
  exact nz (ker v hv (no v hv)).symm

theorem no_growth {p : ℕ} [Fact p.Prime] {G S V : Type} [Group G] [Finite S]
    [Zero S] [MulAction G S] [Zero V] (pg : IsPGroup p G)
    (fixed : (0:S) ∈ MulAction.fixedPoints G S)
    (size : (∃ a : S, a ≠ 0) → p ∣ Nat.card S)
    (loc : S → V) (frobenius : V → V)
    (ker : ∀ s ∈ MulAction.fixedPoints G S, loc s = 0 → s = 0)
    (inertia : ∀ s ∈ MulAction.fixedPoints G S, frobenius (loc s) = loc s)
    (silent : ∀ v, frobenius v = v → v = 0) : ∀ s : S, s = 0 :=
  descend pg fixed size loc ker (fun s hs => silent _ (inertia s hs))

theorem exact_rank {r d s a b e t : ℕ} (binary : e ≤ 1)
    (kernel : d = 2*t+e) (control : r+2*s+2*t = d)
    (image : a+r = d) (free : b+2*s = a) :
    r = e ∧ s = 0 ∧ a = 2*t ∧ b = 2*t := by omega

/-- First-layer dimensions from the two descent matrices. -/
theorem prescription {m n r k u e t s l : ℕ}
    (binary : e ≤ 1) (rows : m = n + (2*t+e))
    (dual : k+n = m) (radical : u+2*t = k)
    (kummer : r+2*s = u) (localSum : l = m+n) :
    r = e ∧ s = 0 ∧ k-r = 2*t ∧ l = 2*(t+n)+e := by omega

theorem tuple {ι : Type} (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop)
    (test : ι → ℕ → Prop)
    (law : ∀ q, C q → ∀ i, test i q)
    (hx : 2 ≤ X) (hd : 0 < δ)
    (large : (1000*(n:ℝ))^2 * Window.height N X ^ 4 ≤ (X:ℝ))
    (h : Window.Endpoints N n X δ C) :
    δ * X / (2 * Real.log (2*X:ℝ)) ≤ (Window.interval N C X).card ∧
    ∃ q, X < q ∧ q ≤ 2*X ∧ q.Prime ∧ ¬ q ∣ N ∧ ∀ i, test i q := by
  obtain ⟨q,m,v⟩ := Window.witness N n X δ C hx hd large h
  obtain ⟨a,b,c,d,_⟩ := (Window.member N C X q).mp m
  exact ⟨Window.lower N n X δ C hx hd large h,q,a,b,c,d,law q v⟩

/-- Every alternating pattern indexed by a free orbit can be realized
by summing translates of a skew tensor supported in a single row per orbit.
This statement works even if the characteristic divides the group order. -/
theorem norm_surjective {G I k : Type} [Group G] [Fintype G] [Field k]
    (odd : (2:k) ≠ 0) (B : (G × I) → (G × I) → k)
    (stable : ∀ g x i y j, B (g*x,i) (g*y,j) = B (x,i) (y,j))
    (skew : ∀ u v, B v u = -B u v) :
    ∃ L : (G × I) → (G × I) → k, (∀ u v, L v u = -L u v) ∧
      (∀ x i y j, ∑ g : G, L (g*x,i) (g*y,j) = B (x,i) (y,j)) := by
  classical
  let A := fun u v : G × I => if u.1 = 1 then B u v else 0
  refine ⟨fun u v => (A u v-A v u)/2,fun u v => by ring,?_⟩
  have pick (x : G) (i : I) (y : G) (j : I) :
      ∑ g : G, A (g*x,i) (g*y,j) = B (x,i) (y,j) := by
    simp only [A,stable,mul_eq_one_iff_eq_inv]
    simp
  intro x i y j
  rw [← sum_div,sum_sub_distrib,pick,pick,skew (x,i) (y,j)]
  field_simp
  ring

end Campaign
end EquivariantIwasawaTwists
