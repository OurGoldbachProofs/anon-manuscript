import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Order
namespace GraphMatroidFrontier
open Finset
variable {I : Type} [Fintype I]
local notation "B" => ZMod 2

def bit [DecidableEq I] (x i : I) : B := if x = i then 1 else 0

def quad (c : B) (a : I → B) (b : I → I → B) (x : I → B) :=
  c + (∑ i, a i * x i) + ∑ i, ∑ j, b i j * x i * x j

theorem bitZero (c : B) (a : I → B) (b : I → I → B) : quad c a b 0 = c := by
  simp [quad]

variable [DecidableEq I]

theorem singleBit (c : B) (a : I → B) (b : I → I → B) (i : I) :
    quad c a b (bit i) = c + a i + b i i := by
  simp [quad,bit,mul_ite]

theorem polarization (c : B) (a : I → B) (b : I → I → B) (i j : I) :
    quad c a b (bit i + bit j) - quad c a b (bit i) - quad c a b (bit j) + c =
    b i j + b j i := by
  simp only [quad, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  simp only [bit,mul_ite,mul_one,mul_zero]
  simp; ring

theorem zeroPair (x y : B) : x+x=0 ∧ (x=y ↔ x+y=0) := by
  revert x y; decide +kernel

theorem quadraticVanish (c : B) (a : I → B) (b : I → I → B)
    (d : ∀ i, b i i = 0) (tri : ∀ i j, b i j = 0 ∨ b j i = 0) :
    (∀ x, quad c a b x = 0) ↔ c = 0 ∧ (∀ i, a i = 0) ∧ (∀ i j, b i j = 0) := by
  constructor
  · intro h
    have hc := (bitZero c a b).symm.trans (h 0)
    refine ⟨hc,fun i => ?_,fun i j => ?_⟩
    · simpa [hc,d] using (singleBit c a b i).symm.trans (h (bit i))
    · have e := polarization c a b i j
      rw [h,h,h,hc] at e
      rcases tri i j with r|r
      · exact r
      simpa [r] using e.symm
  · rintro ⟨hc,ha,hb⟩ x
    simp [quad,hc,ha,hb]

theorem twoTests (c : B) (a : I → B) (b : I → I → B)
    (d : ∀ i, b i i = 0) (tri : ∀ i j, b i j = 0 ∨ b j i = 0) :
    (∀ x, quad c a b x = 0) ↔ quad c a b 0 = 0 ∧
      (∀ i, quad c a b (bit i) = 0) ∧ ∀ i j, quad c a b (bit i + bit j) = 0 := by
  refine ⟨fun h => ⟨h _,fun _ => h _,fun _ _ => h _⟩,?_⟩
  rintro ⟨z,u,v⟩
  apply (quadraticVanish c a b d tri).mpr
  rw [bitZero] at z
  refine ⟨z,fun i => ?_,fun i j => ?_⟩
  · simpa [z,d] using (singleBit c a b i).symm.trans (u i)
  have e := polarization c a b i j
  rw [v,u,u,z] at e
  rcases tri i j with r|r
  · exact r
  simpa [r] using e.symm

theorem feasible {X : Type} (L : X → Prop) (f : X → B) (r : (I → B) → X)
    (h : ∀ x, L x ↔ ∃ z, r z = x) (c : B) (a : I → B) (b : I → I → B)
    (d : ∀ i, b i i = 0) (t : ∀ i j, b i j = 0 ∨ b j i = 0)
    (eq : ∀ z, f (r z) = quad c a b z) :
    (∃ x, L x ∧ f x = 1) ↔ ¬(c = 0 ∧ (∀ i, a i = 0) ∧ (∀ i j, b i j = 0)) := by
  rw [← quadraticVanish c a b d t]
  constructor
  · rintro ⟨x,hx,h₁⟩ h₀
    obtain ⟨z,rfl⟩ := (h x).mp hx
    rw [eq,h₀] at h₁
    exact zero_ne_one h₁
  · intro hn
    have he : ∀ u : B, u ≠ 0 → u = 1 := by decide +kernel
    obtain ⟨z,hz⟩ := not_forall.mp hn
    exact ⟨r z,(h _).mpr ⟨z,rfl⟩,by rw [eq]; exact he _ hz⟩

def InDegree {J : Type} (k : ℕ) (f : Finset J → B) : Prop :=
  ∃ a : Finset J → B, ∀ s, f s = ∑ t ∈ s.powerset, if t.card ≤ k then a t else 0

theorem boundedTests {J : Type} [DecidableEq J] {k : ℕ} {f : Finset J → B}
    (hf : InDegree k f) : (∀ s, f s = 0) ↔ (∀ s, s.card ≤ k → f s = 0) := by
  refine ⟨fun h s _ => h s,fun h => ?_⟩
  obtain ⟨a,ha⟩ := hf
  have zero (s : Finset J) (hs : s.card ≤ k) : a s = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have e := h s hs
      rw [ha,Finset.sum_eq_single s] at e
      · simpa [hs] using e
      · intro t ht ne
        have ss := Finset.mem_powerset.mp ht
        have hk := le_trans (card_le_card ss) hs
        simp [ih t (ss.ssubset_of_ne ne) hk]
      · simp
  intro s
  rw [ha]
  exact sum_eq_zero fun t _ => by split <;> first | apply zero _ ‹_› | rfl

theorem cubicTests {J : Type} [DecidableEq J] {f : Finset J → B} (hf : InDegree 3 f) :
    (∃ s, f s = 1) ↔ (∃ s, s.card ≤ 3 ∧ f s = 1) := by
  have e : ∀ u : B, u = 1 ↔ ¬ u = 0 := by decide +kernel
  simp only [e,← not_forall,← not_imp]
  exact not_congr (boundedTests hf)

end GraphMatroidFrontier
