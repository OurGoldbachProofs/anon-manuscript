import AlgebraicLifting.StapledonAll.Center

/-! Counting the corner of each box uses the cap rank bound; the
remaining points give a coefficientwise nonnegative polynomial. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

open HStar.Cap

def NaturalCoeffs (a : ℝ[X]) := ∀ i, ∃ n : ℕ, a.coeff i = n

theorem NaturalCoeffs.nonneg {a : ℝ[X]} (ha : NaturalCoeffs a) (i : ℕ) :
    0 ≤ a.coeff i := by obtain ⟨n,hn⟩ := ha i; rw [hn]; exact Nat.cast_nonneg _

namespace Layer
variable {β ι : Type} [Fintype β] [Fintype ι] {l : ℕ} (L : Layer β ι l)

theorem parts : L.rows (fun r => r < l) =
    L.rows (fun r => r = 0) + L.rows (fun r => 0 < r ∧ r < l) := by
  ext t
  rw [rows,rows,rows,map_add,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
    ← Nat.cast_add,←Nat.card_sum]
  let A := L.Slice (fun r => r = 0) t
  let B := L.Slice (fun r => 0 < r ∧ r < l) t
  let f : A ⊕ B → L.Slice (fun r => r < l) t := Sum.elim
    (fun y => ⟨y.val,by rw [y.property]; exact Nat.cast_pos.mpr L.pos⟩)
    (fun y => ⟨y.val,y.property.2⟩)
  symm
  apply congrArg Nat.cast
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Subtype.ext (show a.val = b.val from by exact congrArg (fun y : L.Slice (fun r => r < l) t => y.val) he))
    · have h : a.val = b.val := congrArg Subtype.val he
      exact (b.property.1.ne (by rw [←h,a.property])).elim
    · have h : a.val = b.val := congrArg Subtype.val he
      exact (a.property.1.ne (by rw [h,b.property])).elim
    exact congrArg Sum.inr (Subtype.ext (show a.val = b.val from by exact congrArg (fun y : L.Slice (fun r => r < l) t => y.val) he))
  intro y
  rcases (y.val.property.2 L.c).1.eq_or_lt with h|h
  · exact ⟨Sum.inl ⟨y.val,h.symm⟩,rfl⟩
  exact ⟨Sum.inr ⟨y.val,h,y.property⟩,rfl⟩

end Layer

namespace Cover
variable {d l : ℕ} {P : Set (Fin d → ℝ)} (D : Cover P l)

theorem layer_rank {k : ℕ} (hk : 1 ≤ k) (hu : k < d) :
    count P 1 + 1 ≤ (D.B.layer (tilt (embedZ (D.w D.o)) D.q) k).card + (d+1) := by
  have ht : D.B.transverse (tilt (embedZ (D.w D.o)) D.q) :=
    fun x hx i hi => D.good.2.2 ⟨x,hx⟩ ⟨i,(D.B.mem_marks _ _).mpr hi⟩
  rw [← D.size]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  exact D.B.count_layer ht D.down hk (by omega)

theorem count_rows (hd : 0 < d) (R : ℝ → Prop) (hr : ∀ r, R r → r ≤ l) :
    ∃ a : ℝ[X], (∑ x : D.B.roof, (D.layer x).rows R) * (1-PowerSeries.X)^d =
        (a : PowerSeries ℝ) ∧ NaturalCoeffs a ∧
      (R 0 → ∀ k, 1 ≤ k → k < d → (count P 1 : ℝ) - d ≤ a.coeff k) := by
  choose A hA hN hR using fun x : D.B.roof => (D.layer x).numerator_series
    (by rwa [Fintype.card_fin]) R hr
  simp only [Fintype.card_fin] at hA
  refine ⟨∑ x, A x,?_,?_,?_⟩
  · rw [sum_mul]
    change _ = Polynomial.coeToPowerSeries.ringHom _
    rw [map_sum]
    exact sum_congr rfl fun i _ => hA i
  · intro i
    choose n hn using fun x => hN x i
    exact ⟨∑ x, n x,by rw [finsetSum_coeff,Nat.cast_sum]; exact sum_congr rfl fun x _ => hn x⟩
  intro h₀ k hk hk'
  apply le_trans _ (show ((D.B.layer (tilt (embedZ (D.w D.o)) D.q) k).card:ℝ) ≤ _ from ?_)
  · rw [sub_le_iff_le_add]
    have hm := D.layer_rank hk hk'
    exact_mod_cast (show count P 1 ≤ _ + d from Nat.le_of_succ_le_succ hm)
  rw [finsetSum_coeff,HStar.Cap.layer,card_filter,←sum_finset_coe,Nat.cast_sum]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    have he := hR x h₀
    change 1 ≤ (A x).coeff (univ.filter fun i => (D.B.tile x).coord D.q i < 0).card at he
    rw [D.B.tile_negatives,h] at he
    rw [Nat.cast_one]
    exact he
  rw [Nat.cast_zero]
  exact NaturalCoeffs.nonneg (hN x) k

include D in
theorem pair_series (hp : IntegralHull P) (hf : (interior P).Nonempty) (hd : 0 < d) :
    ∃ a t : ℝ[X], uniform l * hStar P = a + t ∧ NaturalCoeffs a ∧ NaturalCoeffs t ∧
      (∀ i, 1 ≤ i → i < d → (count P 1 : ℝ)-d ≤ a.coeff i) ∧
      (((X-1)*a+hStar P : ℝ[X]) : PowerSeries ℝ) =
        openSeries (interior P)*(1-PowerSeries.X)^(d+1) := by
  have hdim : dim P = d := by
    have hc : Convex ℝ P := by obtain ⟨V,hv,rfl⟩ := hp; exact convex_convexHull _ _
    rw [full_dim hc hf,Fintype.card_fin]
  have hs := (ambient hp hf).1.closed
  rw [hdim] at hs
  obtain ⟨a,ha,ha',hr⟩ := D.count_rows hd (fun r => r = 0) (by
    intro r h; rw [h]; exact Nat.cast_nonneg _)
  obtain ⟨t,ht,ht',_⟩ := D.count_rows hd (fun r => 0 < r ∧ r < l) (fun _ h => h.2.le)
  refine ⟨a,t,?_,ha',ht',hr rfl,?_⟩
  · have h := D.rows_period
    simp only [Layer.parts,sum_add_distrib] at h
    have he : (1 - PowerSeries.X) * (uniform l : PowerSeries ℝ) = 1 - PowerSeries.X ^ l := by
      simpa only [uniform,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,
        Polynomial.coe_X,Polynomial.coe_pow] using
          congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) (mul_neg_geom_sum X l)
    have hh : ((uniform l * hStar P : ℝ[X]) : PowerSeries ℝ) = ((a+t : ℝ[X]) : PowerSeries ℝ) := by
      rw [Polynomial.coe_mul,Polynomial.coe_add,←ha,←ht,←add_mul,h,←he,←hs,pow_succ]
      ring
    ext i
    simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff i) hh
  rw [D.rows_closed] at ha
  rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,
    Polynomial.coe_one,←ha,←hs,pow_succ]
  ring

end Cover
end AlgebraicLifting.StapledonAll
