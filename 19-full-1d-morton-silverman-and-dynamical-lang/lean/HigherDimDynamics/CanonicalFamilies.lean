import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.CanonicalFamilies

variable {X Y R : Type*} [Field R]

def RepeatBy (f : X → X) (x : X) (M : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ M ∧ f^[i] x = f^[j] x

theorem orbitMap (f : X → X) (g : Y → Y) (π : X → Y)
    (eqn : ∀ x, π (f x) = g (π x)) (x : X) (k : ℕ) :
    π (f^[k] x) = g^[k] (π x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', eqn, ih, Function.iterate_succ_apply']

theorem descend (f : X → X) (g : Y → Y) (π : X → Y)
    (eqn : ∀ x, π (f x) = g (π x)) {x : X} {M : ℕ} (hr : RepeatBy f x M) :
    RepeatBy g (π x) M := by
  obtain ⟨i,j,hij,hj,h⟩ := hr
  exact ⟨i,j,hij,hj, by rw [← orbitMap f g π eqn, ← orbitMap f g π eqn, h]⟩

theorem fibreReturn {f : X → X} {x : X} {i p A B : ℕ}
    (hp : 0 < p) (hi : i ≤ A) (hper : p ≤ A)
    (ret : RepeatBy (f^[p]) (f^[i] x) B) : RepeatBy f x (A*B+A) := by
  obtain ⟨j,k,hjk,hk,h⟩ := ret
  refine ⟨p*j+i, p*k+i, Nat.add_lt_add_right ((Nat.mul_lt_mul_left hp).mpr hjk) i,
    Nat.add_le_add (Nat.mul_le_mul hper hk) hi, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_mul]
  exact h

theorem scale (f : X → X) (h : X → R) (q : R)
    (eqn : ∀ x, h (f x) = q*h x) (x : X) (i : ℕ) :
    h (f^[i] x) = q^i*h x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', eqn, ih, pow_succ', mul_assoc]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The fibre at a periodic base point is acted on by the return map.
The return estimate is needed only at indices certified by the base. -/
theorem blockStep {A B : ℕ} (f : X → X) (g : Y → Y) (π : X → Y)
    (h : X → R) (q ε : R) (hq : 1 ≤ q)
    (eqn : ∀ x, h (f x) = q*h x) (x : X) (hn : 0 ≤ h x)
    (base : RepeatBy g (π x) A) (small : q^A*h x ≤ ε)
    (fibre : ∀ i p : ℕ, 0 < p → i+p ≤ A →
      g^[i] (π x) = g^[i+p] (π x) → h (f^[i] x) ≤ ε →
      RepeatBy (f^[p]) (f^[i] x) B) : RepeatBy f x (A*B+A) := by
  obtain ⟨i,j,hij,hj,hb⟩ := base
  have ht : h (f^[i] x) ≤ ε := by
    rw [scale f h q eqn]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega : i ≤ A)) hn).trans small
  exact fibreReturn (p := j-i) (by omega) (by omega) (by omega)
    (fibre i (j-i) (by omega) (by omega) (by rwa [Nat.add_sub_cancel' hij.le]) ht)

theorem repeatedZero {q : R} (hq : 1 < q) (f : X → X) (h : X → R)
    (eqn : ∀ x, h (f x) = q*h x) (x : X) {M : ℕ} (hr : RepeatBy f x M) :
    h x = 0 := by
  obtain ⟨i,j,hij,_,hij'⟩ := hr
  have hpow := pow_lt_pow_right₀ hq hij
  have hmul := congrArg h hij'
  rw [scale f h q eqn, scale f h q eqn] at hmul
  by_contra hne
  exact hpow.ne (mul_right_cancel₀ hne hmul)

/-- Send the first M+1 iterates into a finite alphabet. -/
theorem boundedOrbit {M : ℕ} (f : X → X) (x : X) (S : Finset X)
    (hs : S.card ≤ M) (mem : ∀ i ≤ M, f^[i] x ∈ S) : RepeatBy f x M := by
  have hlt : S.card < (Finset.range (M+1)).card := by rw [Finset.card_range]; omega
  obtain ⟨i,hi,j,hj,ne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun i => f^[i] x) (fun i hi => mem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact ⟨i,j,h,by omega,he⟩
  · exact ⟨j,i,h,by omega,he.symm⟩

#print axioms orbitMap
#print axioms descend
#print axioms fibreReturn
#print axioms scale
#print axioms blockStep
#print axioms repeatedZero
#print axioms boundedOrbit
end HigherDimDynamics.CanonicalFamilies
