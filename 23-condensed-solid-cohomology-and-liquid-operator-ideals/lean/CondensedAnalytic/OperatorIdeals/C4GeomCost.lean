import CondensedAnalytic.OperatorIdeals.C4GeomFiber
import CondensedAnalytic.OperatorIdeals.C4GeomSum
import CondensedAnalytic.OperatorIdeals.C4Atom

/-! A deterministic cost bound for the average on a seven-dimensional null cone. -/
noncomputable section
open Finset Module CondensedAnalytic.OperatorIdeals.C3
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {ι : Type} [Fintype ι]
    {B : LinearMap.BilinForm (ZMod p) E} {U : Submodule (ZMod p) E}

def strip (f : ι → E →ₗ[ZMod p] ZMod p) (S : Finset E) (i j : ι) : ℝ :=
  ∑ y ∈ S, mark p (f i y) (f j y)

lemma single_price (hp : 3 ≤ p) (f : ι → E →ₗ[ZMod p] ZMod p) (y : E) :
    HalfCost (fun i j => mark p (f i y) (f j y)) ((p:ℝ) * Fintype.card ι) := by
  let g (_ : Unit) (i : ι) := f i y
  let x (_ : Unit) (z : ZMod p) (j : ι) := mark p z (f j y)
  have h := weighted_cost g x (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ z j => mark_bound hp _ _)
  simpa only [g,x,Fintype.card_unit,ZMod.card,Nat.cast_one,one_mul,Fintype.sum_unique] using h

lemma strip_price (hp : 3 ≤ p) (f : ι → E →ₗ[ZMod p] ZMod p) (S : Finset E) :
    HalfCost (strip f S) ((S.card:ℝ)^2*((p:ℝ)*Fintype.card ι)) := by
  have he : strip f S = fun i j => ∑ y : ↥S, mark p (f i y.val) (f j y.val) := by
    funext i j
    exact (sum_coe_sort S (fun y => mark p (f i y) (f j y))).symm
  rw [he]
  have h := HalfCost.sum (M := fun y : ↥S => fun i j => mark p (f i y.val) (f j y.val))
    (by positivity) (fun y => single_price hp f y.val)
  rw [Fintype.card_coe] at h
  exact h

variable [Fintype E] [DecidableEq E]

theorem three_price (hp : 3 ≤ p) (f : ι → E →ₗ[ZMod p] ZMod p)
    (V : Submodule (ZMod p) E) (hv : finrank (ZMod p) V = 3) :
    HalfCost (strip f (points V)) (16*(Fintype.card ι:ℝ)*(p:ℝ)^5) := by
  have h := (atom hp V hv f).scale (Fintype.card V)
  have hpos : 0 < (Fintype.card V:ℝ) := by positivity
  have he : strip f (points V) = fun i j => (Fintype.card V:ℝ) *
      ((Fintype.card V:ℝ)⁻¹ * ∑ y : V, mark p (f i y.val) (f j y.val)) := by
    funext i j
    rw [mul_inv_cancel_left₀ hpos.ne']
    exact sum_subtype (points V) (fun _ => points_mem) (fun y => mark p (f i y) (f j y))
  rw [he]
  apply h.mono
  rw [abs_of_pos hpos,Module.card_eq_pow_finrank (K := ZMod p) (V := V),ZMod.card,hv,Nat.cast_pow]
  exact le_of_eq (by ring)

theorem piece_price (hp : 3 ≤ p) (f : ι → E →ₗ[ZMod p] ZMod p)
    (V W : Submodule (ZMod p) E) (hv : finrank (ZMod p) V = 3)
    (hw : finrank (ZMod p) W = 2) (hsub : points W ⊆ points V) :
    HalfCost (strip f (points V \ points W)) (34*(Fintype.card ι:ℝ)*(p:ℝ)^5) := by
  have h₁ := three_price hp f V hv
  have h₂ := (strip_price hp f (points W)).neg
  rw [points_card hw,Nat.cast_pow] at h₂
  have he : strip f (points V \ points W) = strip f (points V) + -strip f (points W) := by
    funext i j
    simp only [strip,sum_sdiff_eq_sub hsub,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
  rw [he]
  exact (HalfCost.append (k := 1) (a := 16*(Fintype.card ι:ℝ)*(p:ℝ)^5) zero_lt_one
    (by simpa using h₁) h₂).mono (le_of_eq (by ring))

theorem outside_price (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (hr : finrank (ZMod p) U = 3) (hu : NullSpace B U)
    (f : ι → E →ₗ[ZMod p] ZMod p) :
    HalfCost (strip f (outside U B)) (136*(Fintype.card ι:ℝ)*(p:ℝ)^11) := by
  let S := outside U B
  let J := S.image (blade U)
  let D (P : ↥J) := S.filter fun y => blade U y = P.val
  have hd' (P : ↥J) : HalfCost (strip f (D P)) (34*(Fintype.card ι:ℝ)*(p:ℝ)^5) := by
    obtain ⟨V,W,hv,hw,hsub,he⟩ := fiber_spaces hp hs hb hd hr hu P.property
    change HalfCost (strip f ((outside U B).filter fun y => blade U y = P.val)) _
    rw [he]
    exact piece_price hp f V W hv hw hsub
  have he : strip f (outside U B) = fun i j => ∑ P : ↥J, strip f (D P) i j := by
    funext i j
    have ht (y : E) (hy : y ∈ S) : blade U y ∈ J := mem_image_of_mem _ hy
    exact ((sum_coe_sort J (fun P => strip f (S.filter fun y => blade U y = P) i j)).trans
      (sum_fiberwise_of_maps_to ht (fun y => mark p (f i y) (f j y)))).symm
  rw [he]
  apply (HalfCost.sum (M := fun P => strip f (D P)) (by positivity) hd').mono
  have hcard : (Fintype.card ↥J:ℝ) ≤ 2*(p:ℝ)^3 := by
    rw [Fintype.card_coe]
    exact_mod_cast blade_count hp hs hb hd hr hu
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
    (by positivity)).trans_eq (by ring)

theorem cone_cost (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (f : ι → E →ₗ[ZMod p] ZMod p) :
    HalfCost (fun i j => ((cone B).card:ℝ)⁻¹ * ∑ y ∈ cone B, mark p (f i y) (f j y))
      (1000*(Fintype.card ι:ℝ)*(p:ℝ)^5) := by
  obtain ⟨U,hr,hu⟩ := witt (m := 3) hp hs hb hd
  let D := (cone B).filter fun x => x ∈ U
  have hc : D.card ≤ p^3 := by
    rw [← points_card hr]
    exact card_le_card fun _ hx => points_mem.mpr (mem_filter.mp hx).2
  have h₁ : HalfCost (strip f D) ((Fintype.card ι:ℝ)*(p:ℝ)^11) := by
    apply (strip_price hp f D).mono
    have hh : (D.card:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hc
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
      (by positivity)).trans
    rw [show ((p:ℝ)^3)^2*((p:ℝ)*Fintype.card ι) = (Fintype.card ι:ℝ)*(p:ℝ)^7 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by decide : 7 ≤ 11))
      (Nat.cast_nonneg _)
  have h₂ := outside_price hp hs hb hd hr hu f
  have he : strip f (cone B) = strip f D + strip f (outside U B) := by
    funext i j
    exact (sum_filter_add_sum_filter_not (cone B) (fun x => x ∈ U)
      (fun y => mark p (f i y) (f j y))).symm
  have h₃ : HalfCost (strip f (cone B)) (274*(Fintype.card ι:ℝ)*(p:ℝ)^11) := by
    rw [he]
    exact (HalfCost.append (k := 1) (a := (Fintype.card ι:ℝ)*(p:ℝ)^11) zero_lt_one
      (by simpa using h₁) h₂).mono (le_of_eq (by ring))
  apply (h₃.scale ((cone B).card:ℝ)⁻¹).mono
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpow : p^6 ≥ 2 := by exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by decide) p)
  have hcard : (p:ℝ)^6 ≤ 2*((cone B).card:ℝ) := by
    rw [card_cone,odd_zeros (m := 3) hp hs hb hd]
    exact_mod_cast (by omega : p^6 ≤ 2*(p^6-1))
  have hpos : 0 < ((cone B).card:ℝ) := by linarith only [hcard,pow_pos hp' 6]
  rw [abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
  have hh := mul_le_mul_of_nonneg_right hcard (show (0:ℝ) ≤ 274*Fintype.card ι*(p:ℝ)^5 by positivity)
  linarith only [hh,show 0 ≤ (cone B).card*(Fintype.card ι:ℝ)*(p:ℝ)^5 by positivity]

end CondensedAnalytic.OperatorIdeals.Further
