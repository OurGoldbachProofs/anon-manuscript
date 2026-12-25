import Char2Symplectic.Universal.HenselLift
import Char2Symplectic.Universal.MonomialBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Universal.Frequency

open MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- Any finite family of distinct nonsingular common zeros, over an arbitrary field. -/
theorem smoothFamilyBound {S : Type} [Fintype S] (f : ι → MvPolynomial ι K) (D : ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D) (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S ≤ (D+1) ^ Fintype.card ι := by
  choose y hy he using fun s => henselLift f D (x s) (hz s) (hj s)
  let L := FractionRing (PowerSeries K)
  let a := algebraMap (PowerSeries K) L
  let b := a.comp (algebraMap K (PowerSeries K))
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hi : Function.Injective (fun s => a ∘ y s) := by
    intro s t h
    apply hx
    funext i
    rw [← hy s, ← hy t, show y s i = y t i from ha (congrFun h i)]
  refine perturbedBound D _ hi (fun i => MvPolynomial.map b (f i)) ?_
    (a PowerSeries.X) (by rw [← map_zero a]; exact ha.ne PowerSeries.X_ne_zero) ?_
  · intro i
    apply Finset.sup_le
    intro e he'
    exact (le_totalDegree (support_map_subset b (f i) he')).trans (hd i)
  · intro s i
    have h := congrArg a (he s i)
    rw [map_add, map_mul, map_pow, map_zero, aeval_def, eval₂_comp_left] at h
    rw [eval_map]
    exact h

/-- The bound also implies finiteness when the ground field is infinite. -/
theorem smoothFiberBound (f : ι → MvPolynomial ι K) (D : ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D) :
    let S := {x : ι → K // (∀ i, eval x (f i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0}
    Finite S ∧ Nat.card S ≤ (D+1) ^ Fintype.card ι := by
  intro S
  have bound {T : Type} [Fintype T] (g : T → S) (h : Function.Injective g) :=
    smoothFamilyBound f D hd (Subtype.val ∘ g) (Subtype.val_injective.comp h)
      (fun s => (g s).property.1) (fun s => (g s).property.2)
  have hfin : Finite S := by
    apply Finite.of_not_infinite
    intro h
    let n := (D+1) ^ Fintype.card ι
    have hle := bound (fun i : Fin (n+1) => Infinite.natEmbedding S i)
      ((Infinite.natEmbedding S).injective.comp Fin.val_injective)
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self n hle
  let : Fintype S := Fintype.ofFinite S
  exact ⟨hfin, by rw [Nat.card_eq_fintype_card]; exact bound id Function.injective_id⟩

#print axioms smoothFiberBound
end Char2Symplectic.Universal.Frequency
