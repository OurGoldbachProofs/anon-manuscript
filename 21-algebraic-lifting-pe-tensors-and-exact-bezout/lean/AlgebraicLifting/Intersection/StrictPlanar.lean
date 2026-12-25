import AlgebraicLifting.Intersection.StrictRank
import AlgebraicLifting.Intersection.BernsteinEquality

/-! # A planar converse with no smoothness requirement

A bad face gives at least one extra class in the graded quotient. Only
the first polygon needs to be the actual Newton polygon. The other
polygon may be a support bound. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset
open scoped Pointwise

variable {K : Type} [Field K] {P : Fin 2 → MixedVolume.Poly (Fin 2)}
    {f : Fin 2 → MvPolynomial (Fin 2) K}

open AlgebraicLifting.Intersection.Strict in
theorem planar_deficit (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (h0 : f 0 ≠ 0) (he : (P 0).body = hull ((f 0).support.image Finsupp.equivFunOnFinite))
    (hr : IsRelPrime (f 0) (f 1)) (hbad : ¬ BernsteinCondition P f)
    (Z : Finset (Fin 2 → K)) (hz : ∀ x ∈ Z, TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) + 1 ≤ mixedVolume (fun i => (P i).body) := by
  classical
  unfold BernsteinCondition at hbad
  push Not at hbad
  obtain ⟨w,hw,y,hy⟩ := hbad
  let x : Z → Fin 2 → K := Subtype.val
  obtain ⟨p,hp⟩ := localInterpolation_basis f x Subtype.val_injective (fun s => hi _ s.property)
  obtain ⟨N,hN⟩ := representatives_bounded p
  obtain ⟨u,t,ht,hu⟩ := bottom_bump w hw N
  let B := blockPoly (fun _ : Fin 2 => ()) (fun _ => N+1)
  have hc : IsCompact B := blockPoly_compact _ _
  have hv : Convex ℝ B := blockPoly_convex _ _
  have hb : ∃ a, embed a ∈ B := ht.1.imp fun _ h => h.1
  rw [← sum_attach Z (multiplicity f)]
  apply mv_of_diff P B hc hb 0
  intro n _
  let k := n + step 0 + step 1
  obtain ⟨s,hR⟩ := bottom_region w P k
  have hm : IsBottom w (cell P B k) (t+s) := ht.add hR
  obtain ⟨a,ha,hv'⟩ := boundary_value hm hy.1
  obtain ⟨q,hq,hqx⟩ := region_multiplier P x (Or.inr fun z => (hz _ z.property).1) k
  have hq' (z) : eval (x z) (atom K u * q) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (eval_term_ne _ _ (hz _ z.property).1) (hqx z)
  have hd := extra_rank (space_finite K P hc k) (both_le hs) f x p hp _
    hq' (functional w (t+s) y) a ha hv' (fun b => by
      obtain ⟨h1,h2⟩ := interior_shift hu hR (hN b) hq
      exact ⟨h1, by rw [functional_apply, h2, map_zero]⟩)
    (fun _ h => kills_rows hs ⟨t,ht⟩ hy n hm h)
  rw [← two_difference hs hc hv hb h0 he hr n]
  rw [Fintype.card_fin] at hd
  exact_mod_cast hd

theorem planar_exact_iff [IsAlgClosed K] (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (h0 : f 0 ≠ 0) (he : (P 0).body = hull ((f 0).support.image Finsupp.equivFunOnFinite))
    (hr : IsRelPrime (f 0) (f 1))
    (Z : Finset (Fin 2 → K)) (hz : ∀ x, x ∈ Z ↔ TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) = mixedVolume (fun i => (P i).body) ↔
      BernsteinCondition P f := by
  refine ⟨fun h => ?_,fun h => bernsteinEquality P f hs h Z hz⟩
  by_contra hbad
  have hd := planar_deficit hs h0 he hr hbad Z (fun x hx => (hz x).mp hx) hi
  linarith only [hd,h]

end AlgebraicLifting.Intersection
