import ExactBezout.Exact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Frequency
open MvPolynomial
variable {ι K S : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {ρ : Type} [Fintype ρ] [Fintype S]

omit [DecidableEq ι] [Fintype ι] in
theorem mapPoint {L : Type} [Field L] (e : K →+* L) (x : ι → K)
    (p : MvPolynomial ι K) : eval (e ∘ x) (MvPolynomial.map e p) = e (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]

/-- One choice of equation per slot, allowed to vary with the point. Different
slots can have different menus and different degree budgets. -/
theorem selectionBound (f : ι → ρ → MvPolynomial ι K) (D : ι → ℕ)
    (hd : ∀ i a, (f i a).totalDegree ≤ D i)
    (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i a, eval (x s) (f i a) = 0)
    (hj : ∀ s, ∃ k : ι → ρ,
      (Matrix.of fun i j => eval (x s) (pderiv j (f i (k i)))).det ≠ 0) :
    Fintype.card S ≤ ∏ i, D i := by
  classical
  let R := MvPolynomial (ι × ρ) K
  let L := FractionRing R
  let u := algebraMap R L
  let e : K →+* L := u.comp C
  let g : ι → MvPolynomial ι L := fun i => ∑ a, C (u (X (i,a))) * MvPolynomial.map e (f i a)
  have hg (i) : (g i).totalDegree ≤ D i := by
    apply Finset.sup_le
    intro m hm
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp (support_sum hm)
    apply (le_totalDegree ha).trans
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply Finset.sup_le
    exact fun d h => (le_totalDegree (support_map_subset e (f i a) h)).trans (hd i a)
  have hi : Function.Injective (fun s => e ∘ x s) := by
    intro s t h
    exact hx (funext fun j => e.injective (congrFun h j))
  have hder (s : S) :
      (Matrix.of fun i j => eval (e ∘ x s) (pderiv j (g i))).det ≠ 0 := by
    let J : Matrix ι ι R := Matrix.of fun i j => ∑ a, X (i,a) * C (eval (x s) (pderiv j (f i a)))
    have eq : (Matrix.of fun i j => eval (e ∘ x s) (pderiv j (g i))) = u.mapMatrix J := by
      ext i j
      simp only [g, J, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_map, map_mul, mapPoint, eval_C]
      rfl
    obtain ⟨k, hk⟩ := hj s
    let v : (ι × ρ) → K := fun t => if t.2 = k t.1 then 1 else 0
    have spec : (eval v).mapMatrix J =
        Matrix.of (fun i j => eval (x s) (pderiv j (f i (k i)))) := by
      ext i j
      simp [J, v, ite_mul]
    rw [eq, ← RingHom.map_det]
    rw [← map_zero u]
    apply (IsFractionRing.injective R L).ne
    intro h
    have hh := congrArg (eval v) h
    rw [RingHom.map_det, spec, map_zero] at hh
    exact hk hh
  refine weightedFamilyBound g (fun _ => 1) D (fun _ => Nat.one_pos) ?_ _ hi ?_ hder
  · intro i
    rw [one_mul]
    apply Finset.sup_le
    intro m hm
    have h : Finsupp.degree m ≤ D i := (le_totalDegree hm).trans (hg i)
    rwa [Finsupp.degree_eq_weight_one] at h
  intro s i
  simp only [g, map_sum, map_mul, mapPoint, hz, map_zero, mul_zero, Finset.sum_const_zero]

theorem overdetermined (f : ρ → MvPolynomial ι K) (D : ℕ)
    (hd : ∀ a, (f a).totalDegree ≤ D)
    (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s a, eval (x s) (f a) = 0)
    (hj : ∀ s, ∃ k : ι → ρ,
      (Matrix.of fun i j => eval (x s) (pderiv j (f (k i)))).det ≠ 0) :
    Fintype.card S ≤ D ^ Fintype.card ι := by
  simpa using selectionBound (fun _ => f) (fun _ => D) (fun _ => hd) x hx (fun s _ => hz s) hj

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Complete the Jacobian by coordinate rows, different at every point if needed.
Only the added rows pay the size of the field. -/
theorem freeDimensionBound [Fintype K] (f : ι → MvPolynomial (ι ⊕ κ) K) (D : ι → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D i)
    (x : S → (ι ⊕ κ) → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, ∃ k : κ → ι ⊕ κ,
      (Matrix.of fun (i j : ι ⊕ κ) => Sum.elim
        (fun l => eval (x s) (pderiv j (f l))) (fun l => if k l = j then 1 else 0) i).det ≠ 0) :
    Fintype.card S ≤ (∏ i, D i) * Fintype.card K ^ Fintype.card κ := by
  let q := Fintype.card K
  let g : (ι ⊕ κ) → (ι ⊕ κ) → MvPolynomial (ι ⊕ κ) K :=
    Sum.elim (fun i _ => f i) (fun _ j => X j - X j ^ q)
  let d : (ι ⊕ κ) → ℕ := Sum.elim D (fun _ => q)
  have hprod : ∏ i, d i = (∏ i, D i) * q ^ Fintype.card κ := by
    rw [Fintype.prod_sum_type]
    simp [d]
  rw [← hprod]
  refine selectionBound g d ?_ x hx ?_ ?_
  · rintro (i|i) j
    · exact hd i
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_X, totalDegree_X_pow]
    exact max_le Fintype.card_pos le_rfl
  · rintro s (i|i) j
    · exact hz s i
    simp [g, q, FiniteField.pow_card]
  intro s
  obtain ⟨k, hk⟩ := hj s
  refine ⟨Sum.elim Sum.inl k, ?_⟩
  convert hk using 2
  ext i j
  cases i with
  | inl i => rfl
  | inr i =>
    have hq : (q : MvPolynomial (ι ⊕ κ) K) = 0 := by
      simpa only [map_natCast, map_zero, q] using congrArg (C (σ := ι ⊕ κ)) (Nat.cast_card_eq_zero K)
    simp [g, hq, pderiv_X, Pi.single_apply, apply_ite, eq_comm]

#print axioms selectionBound
#print axioms overdetermined
#print axioms freeDimensionBound
end Universal.Frequency
