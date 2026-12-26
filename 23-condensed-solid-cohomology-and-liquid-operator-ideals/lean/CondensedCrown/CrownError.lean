import CondensedCrown.CrownSample

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

variable (h : Large q) (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = b-d)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (P : Family q Y) (w : ℕ → ℝ)

def remaining (l k : ℕ) :=
  budget l - 2*(k:ℝ)*(l-k:ℕ) - (4/7+1/10000:ℝ)*d*k - f (l-k) d

def admissible (k : ℕ) (R : ℝ) :=
  ((k*(b-d):ℕ):ℝ) - s ≤ R ∧ (¬ (a ≤ k ∧ k ≤ c) → f k (b-d) ≤ R)

def Fits (P : Family q Y) (w : ℕ → ℝ) (U : Type) [AddCommGroup U] [Module (ZMod q) U]
    [Fintype U] :=
  ∀ k, k ≤ n → ∀ V : Spaces q U k, ∃ z : ℝ, |z| ≤ (q:ℝ) ∧ (a ≤ k → k ≤ c → z = 0) ∧
    ∀ A : U →ₗ[ZMod q] Y,
      |error P w V.val A - z * full (A.domRestrict V.val)| ≤ (q:ℝ)^(3-(s:ℝ))

include h

omit [Fact q.Prime] in
lemma precision :
    (3:ℝ)^(n+1) * ((((n*(b-d)+n+1:ℕ):ℝ)*q+2) / ((q^s:ℕ):ℝ)) ≤
      (q:ℝ)^(3-(s:ℝ)) := by
  have hq := h.one
  have hp : 0 < (q:ℝ) := by linarith
  rw [Nat.cast_pow,← mul_div_assoc,Real.rpow_sub hp,Real.rpow_natCast,Real.rpow_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have ht : (3:ℝ)^(n+1) ≤ q := (le_add_of_nonneg_right zero_le_one).trans h.coef
  have hh : (((n*(b-d)+n+1:ℕ):ℝ)*q+2) ≤ (q:ℝ)*q := by
    linarith only [mul_le_mul_of_nonneg_right h.residual hp.le,hq]
  exact (mul_le_mul ht hh (by positivity) hp.le).trans_eq (by ring)

lemma get_tables (hc : Joint.Contract q Y a c n (b-d) (q^s)) :
    ∃ (P : Family q Y) (w : ℕ → ℝ), (∀ u, |w u| ≤ 3^(n+1)) ∧ Fits P w U := by
  obtain ⟨P,w,g,hw,hg,he,_,ha⟩ := hc
  refine ⟨P,w,hw,?_⟩
  intro k hk V
  refine ⟨1-g k,(abs_sub _ _).trans ?_,fun hl hr => by rw [he k hl hr,sub_self],?_⟩
  · rw [abs_one,add_comm]
    exact (add_le_add_left (hg k) _).trans h.coef
  intro A
  have hh := ha (A.domRestrict V.val) (V.property.le.trans hk)
  rw [V.property] at hh
  unfold error
  convert hh.trans (precision h) using 2
  ring

include hy

lemma tail_price (ht : Fits P w U) (hk : k ≤ n) (V : Spaces q U k)
    {R : ℝ} (hr : admissible k R) :
    Priced q (fun i j => error P w V.val (C i-C j)) (R+5) := by
  obtain ⟨z,hz,hzero,herr⟩ := ht k hk V
  let F (A : U →ₗ[ZMod q] Y) := full (A.domRestrict V.val)
  let E (A : U →ₗ[ZMod q] Y) := error P w V.val A - z * F A
  let g (i : ι) := (C i).domRestrict V.val
  have hc : Priced q (fun i j => z * F (C i-C j)) (R+4) := by
    by_cases hm : a ≤ k ∧ k ≤ c
    · simp only [hzero hm.1 hm.2,zero_mul]
      exact Priced.zero _ _
    have hf := basic h V.property hy (Nat.sub_le b d) g
    have h' := hf.scale h.one z (show |z| ≤ (q:ℝ)^(1:ℝ) by rw [Real.rpow_one]; exact hz)
    exact h'.mono h.one (by linarith only [hr.2 hm])
  let _ := hom_finite (q := q) V.val Y
  let _ := Fintype.ofFinite (V.val →ₗ[ZMod q] Y)
  let e (A : V.val →ₗ[ZMod q] Y) := (1-z) * full A - ∑ u ∈ Icc a c, w u *
    ((((q^s:ℕ):ℝ)^2)⁻¹ * ∑ j, full ((P u j).comp A))
  have eh (A : U →ₗ[ZMod q] Y) : E A = e (A.domRestrict V.val) := by
    unfold E error F e; ring
  have he (A : V.val →ₗ[ZMod q] Y) : |e A| ≤ (q:ℝ)^(3-(s:ℝ)) := by
    obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective V.val.subtype V.val.ker_subtype
    have heq : (A.comp L).domRestrict V.val = A := by
      change (A.comp L).comp V.val.subtype = A
      rw [LinearMap.comp_assoc,hL,LinearMap.comp_id]
    rw [← heq,← eh]
    exact herr _
  have hh := bucket_cost (fun _ : Unit => g) (fun _ A j => e (A - g j))
    (by positivity : 0 ≤ (q:ℝ)^(3-(s:ℝ))) (fun _ _ _ => he _)
  unfold bucket at hh
  simp only [Fintype.card_unit,Nat.cast_one,inv_one,one_mul,Fintype.sum_unique] at hh
  have hp : 0 < (q:ℝ) := lt_of_lt_of_le zero_lt_one h.one
  have ht' : Priced q (fun i j => E (C i-C j)) (R+4) := by
    simp_rw [eh]
    refine hh.mono ?_
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := V.val →ₗ[ZMod q] Y),
      ZMod.card,Module.finrank_linearMap,V.property,hy,Nat.cast_pow,mul_comm _ (Fintype.card ι:ℝ),
      mul_assoc,← Real.rpow_natCast (q:ℝ) (k*(b-d)),← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.one
      (by linarith only [hr.1])) (Nat.cast_nonneg _)
  have hg := ht'.plus hc h.big
  simpa only [E,sub_add_cancel,add_assoc,show (4:ℝ)+1=5 by norm_num] using hg

end CondensedCrown.Crown
