import AlgebraicLifting.MixedVolume.LiftEvaluation
import AlgebraicLifting.MixedVolume.Independent
import AlgebraicLifting.MixedVolume.VolumePolarization
import AlgebraicLifting.Core.Selection

/-! # Characteristic-free Bernstein upper bounds

The vertex coefficients are chosen over an infinite extension before
lifting, avoiding the finitely many exceptional row spaces. No generic
root count, smoothness of a compactification or separability assumption
on the original field is used. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset MeasureTheory
open AlgebraicLifting.Core

variable {ι K S : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype S]

theorem infiniteFamily {k : Type} [Field k] [Infinite k] [Algebra k K] (P : ι → Poly ι)
    {u : Parameters P → K} (hu : AlgebraicIndependent k u) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, x s i ≠ 0)) :
    (Fintype.card S : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  let L := FractionRing (PowerSeries K)
  let a := algebraMap (PowerSeries K) L
  let e := a.comp (algebraMap K (PowerSeries K))
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have ht : a PowerSeries.X ≠ 0 := (map_ne_zero_iff _ ha).mpr PowerSeries.X_ne_zero
  obtain ⟨N,he⟩ := interpolation_simplex x hx a
  let B := blockPoly (fun _ : ι => ()) (fun _ => N)
  have hc : IsCompact B := blockPoly_compact _ _
  have hb : B ⊆ Set.Ici 0 := fun _ hu => hu.1
  have h0 : ∃ u, embed u ∈ B := by
    refine ⟨0,?_⟩
    rw [show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
    exact zero_mem_blockPoly _ _
  obtain ⟨g,J,b,_,_,_,hle,rel,eq⟩ := independent_difference hu e ht hc hb f hs
  choose y hy hp using fun s => pencilLift f g (x s) (hz s) (hj s)
  let Y := fun s => a ∘ y s
  have hr (s) : Annuls J (Y s) := by
    refine rel (Y s) (fun i => ?_)
    have H := congrArg a (hp s i)
    simp only [map_zero,map_add,map_mul,aeval_def,eval₂_comp_left] at H
    rw [perturb,map_add,smul_eval,eval_map,eval_map]
    exact H
  have hv : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, Y s i ≠ 0) := by
    refine h.imp_right fun ht' s i => (map_ne_zero_iff a ha).mpr ?_
    intro hsi
    exact ht' s i (by rw [← hy s i,hsi,map_zero])
  apply mv_of_diff P B hc h0 b
  intro n hn
  rw [← eq n hn]
  exact Nat.cast_le.mpr (evaluation_bound P hc hle Y hr (he y hy) hv _)

/-- Base change preserves the specified simple points. -/
theorem bernsteinFamily (P : ι → Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, x s i ≠ 0)) :
    (Fintype.card S : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  let k := AlgebraicClosure K
  let R := MvPolynomial (Parameters P) k
  let E := FractionRing R
  let j := IsScalarTower.toAlgHom k R E
  have hj' : Function.Injective j := IsFractionRing.injective _ _
  have hu := (MvPolynomial.algebraicIndependent_X (Parameters P) k).map' (f := j) hj'
  let e := (algebraMap k E).comp (algebraMap K k)
  refine infiniteFamily P hu (fun i => MvPolynomial.map e (f i))
    (fun i => map_slice e (hs i)) (fun s => e ∘ x s) ?_ ?_ ?_ ?_
  · exact fun s r he => hx (funext fun j => e.injective (congrFun he j))
  · intro s i
    rw [mapPoint,hz,map_zero]
  · intro s
    simp only [pderiv_map,mapPoint]
    have H := (map_ne_zero_iff e e.injective).mpr (hj s)
    rw [RingHom.map_det] at H
    exact H
  · exact h.imp_right fun ht s i => (map_ne_zero_iff _ e.injective).mpr (ht s i)

theorem torusFamily (P : ι → Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0)
    (ht : ∀ s i, x s i ≠ 0) :
    (Fintype.card S : ℝ) ≤ mixedVolume (fun i => (P i).body) :=
  bernsteinFamily P f hs x hx hz hj (.inr ht)

def SimpleTorusZeros (f : ι → MvPolynomial ι K) :=
  {x : SimpleZeros f // ∀ i, x.val i ≠ 0}

/-- Simple points in the torus. No hypothesis on the other components. -/
theorem torusBKK (P : ι → Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body) :
    Finite (SimpleTorusZeros f) ∧
      (Nat.card (SimpleTorusZeros f) : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  have hf := (exactBezout f (fun i => (f i).totalDegree) (fun _ => le_rfl)).1
  have hft : Finite (SimpleTorusZeros f) := Finite.of_injective
    (fun x : SimpleTorusZeros f => x.val) Subtype.val_injective
  let _ := Fintype.ofFinite (SimpleTorusZeros f)
  refine ⟨hft,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact torusFamily P f hs (fun x : SimpleTorusZeros f => x.val.val)
    (fun _ _ he => Subtype.ext (Subtype.ext he)) (fun x => x.val.property.1)
    (fun x => x.val.property.2) (fun x => x.property)

/-- Affine version, with the zero monomial available in every summand. -/
theorem affineBKK (P : ι → Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body) (h0 : ∀ i, 0 ∈ (P i).body) :
    Finite (SimpleZeros f) ∧
      (Nat.card (SimpleZeros f) : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  have hf := (exactBezout f (fun i => (f i).totalDegree) (fun _ => le_rfl)).1
  let _ := Fintype.ofFinite (SimpleZeros f)
  refine ⟨hf,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact bernsteinFamily P f hs (fun x : SimpleZeros f => x.val) Subtype.val_injective
    (fun x => x.property.1) (fun x => x.property.2) (.inl h0)

/-- The affine Newton body includes the origin even for a zero polynomial. -/
def affinePoly (f : MvPolynomial ι K) : Poly ι :=
  ⟨insert 0 (f.support.image Finsupp.equivFunOnFinite),insert_nonempty _ _⟩

theorem affineNewton (f : ι → MvPolynomial ι K) :
    Finite (SimpleZeros f) ∧
    (Nat.card (SimpleZeros f) : ℝ) ≤ mixedVolume (fun i => (affinePoly (f i)).body) := by
  apply affineBKK
  · intro i
    rw [mem_slice]
    exact fun e he => hull_mem (mem_insert_of_mem (mem_image_of_mem _ he))
  intro i
  rw [← show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
  exact hull_mem (mem_insert_self _ _)

/-- Kushnirenko's unmixed bound, with ordinary Euclidean volume. -/
theorem kushnirenko (Q : Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K Q.body) :
    Finite (SimpleTorusZeros f) ∧ (Nat.card (SimpleTorusZeros f) : ℝ) ≤
      (Fintype.card ι).factorial * volume.real Q.body := by
  rw [← mixedVolume_unmixed Q.body Q.conv Q.nonempty]
  exact torusBKK (fun _ => Q) f hs

end AlgebraicLifting.MixedVolume
