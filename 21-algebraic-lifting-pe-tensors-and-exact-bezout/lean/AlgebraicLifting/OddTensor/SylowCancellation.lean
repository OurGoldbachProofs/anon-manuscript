import AlgebraicLifting.OddTensor.SylowCriterion

/-!
Universal diagonal cancellation as a formal polynomial identity, with an
independent parameter for each pure coefficient. The converse uses just a
single orbit and a family of degree one.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open Finset MvPolynomial
variable {d p D : ℕ} {A R K : Type} {G : Subgroup (Equiv.Perm (Fin d))}

/-- Permuting the positions by any group element preserves the coefficient. -/
def PositionInvariant (G : Subgroup (Equiv.Perm (Fin d))) (T : (Fin d → A) → R) : Prop :=
  ∀ (a : Fin d → A) (g : G), T (a ∘ g.val) = T a

theorem wordOrbit_comp (a : Fin d → A) (g : G) :
    wordOrbit G (a ∘ g.val) = wordOrbit G a :=
  wordOrbit_eq_iff.mpr (mem_wordOrbit.mpr ⟨g, rfl⟩)

theorem comp_mem_wordOrbit_iff (a b : Fin d → A) (g : G) :
    b ∘ g.val ∈ wordOrbit G a ↔ b ∈ wordOrbit G a := by
  rw [← wordOrbit_eq_iff, wordOrbit_comp, wordOrbit_eq_iff]

variable [Fintype A]

theorem mixedClass_eq_wordOrbit (G : Subgroup (Equiv.Perm (Fin d))) (a : Fin d → A)
    (ha : ¬ Pure a) :
    (mixedClass (wordOrbit G) (wordOrbit G a) : Set (Fin d → A)) = wordOrbit G a := by
  classical
  ext b
  simp only [mixedClass, Finset.mem_coe, mem_filter, mem_univ, true_and, wordOrbit_eq_iff]
  exact ⟨And.right, fun h => ⟨fun hb => ha (pure_of_mem_wordOrbit h hb), h⟩⟩

variable [NeZero d]

theorem sylowDiag [CommRing R] [CharP R p] (hm : MixedDivisible p G A)
    (T : (Fin d → A) → R) (hT : PositionInvariant G T) (x : A → R) :
    evalDiag T x = ∑ i, T (fun _ => i) * x i ^ d := by
  apply orbitDiag (p := p) T x (wordOrbit G)
  · intro a b hab
    obtain ⟨g, rfl⟩ := mem_wordOrbit.mp (wordOrbit_eq_iff.mp hab)
    rw [hT, show (∏ j, x ((b ∘ g.val) j)) = ∏ j, x (b j) from
      Equiv.prod_comp g.val (fun j => x (b j))]
  · intro a ha _
    rw [← Set.ncard_coe_finset, mixedClass_eq_wordOrbit G a ha]
    exact hm a ha

/-- The inner variables are parameters, the outer ones are tensor arguments. -/
def UniversalCancellation (G : Subgroup (Equiv.Perm (Fin d))) (K A : Type)
    [Field K] [Fintype A] (D : ℕ) : Prop :=
  ∀ T : (Fin d → A) → MvPolynomial A K,
    (∀ a, (T a).totalDegree ≤ D) → (∀ i, T (fun _ => i) = X i) → PositionInvariant G T →
      evalDiag (C ∘ T) X = ∑ i, C (X i : MvPolynomial A K) * X i ^ d

variable [Field K] [CharP K p]

theorem cancellation_iff_mixed (hD : 1 ≤ D) :
    UniversalCancellation G K A D ↔ MixedDivisible p G A := by
  classical
  constructor
  · intro h a ha
    let T : (Fin d → A) → MvPolynomial A K := fun b =>
      if Pure b then X (b 0) else if b ∈ wordOrbit G a then 1 else 0
    have hd (b) : (T b).totalDegree ≤ D := by
      unfold T
      split
      · rwa [totalDegree_X]
      split <;> simp
    have he (i) : T (fun _ => i) = X i := by
      simp [T, show Pure (fun _ : Fin d => i) from ⟨i, rfl⟩]
    have hi : PositionInvariant G T := by
      intro b g
      by_cases hb : Pure b
      · obtain ⟨i, rfl⟩ := hb
        rfl
      have hb' : ¬ Pure (b ∘ g.val) :=
        fun h' => hb (pure_of_mem_wordOrbit (mem_wordOrbit.mpr ⟨g, rfl⟩) h')
      simp [T, hb, hb', comp_mem_wordOrbit_iff]
    have hsum := congrArg (fun P => eval (fun _ => (0 : K))
      (eval (fun _ => (1 : MvPolynomial A K)) P)) (h T hd he hi)
    have hc (b) : eval (fun _ => (0 : K)) (T b) =
        if b ∈ wordOrbit G a then 1 else 0 := by
      by_cases hb : Pure b
      · have hn : b ∉ wordOrbit G a := fun h' => ha (pure_of_mem_wordOrbit h' hb)
        simp [T, hn, hb]
      unfold T
      rw [ite_eq_right hb]
      split <;> simp
    simp only [evalDiag, map_sum, map_mul, map_prod, map_pow, Function.comp_apply,
      eval_C, eval_X, prod_const_one, mul_one, one_pow, hc, sum_const_zero,
      ← sum_filter, sum_const, nsmul_eq_mul] at hsum
    have hs : (↑(univ.filter (· ∈ wordOrbit G a)) : Set (Fin d → A)) = wordOrbit G a := by
      ext; simp
    rw [← hs, Set.ncard_coe_finset]
    exact (CharP.cast_eq_zero_iff K p _).mp hsum
  · intro hm T _ he hi
    have h := sylowDiag hm (C ∘ T : _ → MvPolynomial A (MvPolynomial A K))
      (fun b g => congrArg C (hi b g)) X
    simpa only [Function.comp_apply, he] using h

theorem cancellation_iff_power [Nontrivial A] [Fact p.Prime] (hd : 2 ≤ d) (hD : 1 ≤ D) :
    UniversalCancellation G K A D ↔
      MulAction.IsPretransitive G (Fin d) ∧ ∃ e ≥ 1, d = p ^ e :=
  (cancellation_iff_mixed hD).trans (mixed_iff_power hd)

end AlgebraicLifting.OddTensor
