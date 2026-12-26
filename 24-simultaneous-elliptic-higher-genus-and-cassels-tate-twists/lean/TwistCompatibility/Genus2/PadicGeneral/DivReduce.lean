import TwistCompatibility.Genus2.PadicGeneral.DivRelation

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2

section Polynomial

variable {K : Type*} [Field K] {g l m f : K[X]}

theorem monic_factor (h : g ≠ 0) : ∃ t : K[X], ∃ c : K, t.Monic ∧ c ≠ 0 ∧ g = C c * t := by
  have hn := leadingCoeff_ne_zero.mpr h
  refine ⟨_,_,monic_mul_leadingCoeff_inv h,hn,?_⟩
  rw [mul_left_comm,← map_mul,mul_inv_cancel₀ hn,map_one,mul_one]

theorem replace_ordinate (h : g ∣ l^2 - f) (he : g ∣ m-l) :
    g ∣ m^2 - f := by
  have ht := dvd_add (dvd_mul_of_dvd_left he (m+l)) h
  rwa [show (m-l)*(m+l)+(l^2-f) = m^2-f by ring] at ht

theorem quintic_degree (s : Fin 5 → K) {d : K} (hd : d ≠ 0) :
    (polynomial s d).natDegree = 5 := by
  rw [polynomial,natDegree_C_mul hd,natDegree_prod _ _ (fun i _ => (monic_X_sub_C _).ne_zero)]
  simp

theorem residual_factor (hg : g.Monic) (hf : f.natDegree = 5)
    (hn : 2 < g.natDegree) (hl : l.degree < g.degree) (h : g ∣ l^2 - f) :
    ∃ w : K[X], ∃ c : K, w.Monic ∧ c ≠ 0 ∧ w.natDegree < g.natDegree ∧
      l^2 - f = C c * (g*w) := by
  have he : l^2 - f ≠ 0 := by
    intro h0
    have ht := congrArg natDegree (sub_eq_zero.mp h0)
    rw [natDegree_pow,hf] at ht
    omega
  have hs : (l^2 - f).natDegree < 2*g.natDegree := by
    have hm : l.natDegree < g.natDegree := by
      by_cases hx : l = 0
      · rw [hx,natDegree_zero]; omega
      rw [natDegree_lt_iff_degree_lt hx,← degree_eq_natDegree hg.ne_zero]
      exact hl
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow,hf]
    omega
  obtain ⟨a,ha⟩ := h
  have h0 : a ≠ 0 := fun e => he (by rw [ha,e,mul_zero])
  obtain ⟨w,c,hw,hc,hg'⟩ := monic_factor h0
  rw [hg',mul_left_comm] at ha
  rw [ha,natDegree_C_mul hc,hg.natDegree_mul hw] at hs
  exact ⟨w,c,hw,hc,by omega,ha⟩

theorem common_factor (hg : g.Monic) (hl : l.Monic) :
    ∃ t a b : K[X], t.Monic ∧ a.Monic ∧ b.Monic ∧
      g = t * a ∧ l = t * b ∧ IsCoprime a b := by
  have hn : EuclideanDomain.gcd g l ≠ 0 :=
    fun e => hg.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp e).1
  obtain ⟨t,c,ht,hc,he⟩ := monic_factor hn
  have hd : t ∣ EuclideanDomain.gcd g l := by rw [he]; exact dvd_mul_left _ _
  obtain ⟨a,ha⟩ := hd.trans (EuclideanDomain.gcd_dvd_left g l)
  obtain ⟨b,hb⟩ := hd.trans (EuclideanDomain.gcd_dvd_right g l)
  have hma := ht.of_mul_monic_left (show Monic (t*a) by rwa [← ha])
  have hmb := ht.of_mul_monic_left (show Monic (t*b) by rwa [← hb])
  refine ⟨t,a,b,ht,hma,hmb,ha,hb,?_⟩
  let k := EuclideanDomain.gcdA g l
  let j := EuclideanDomain.gcdB g l
  have hk : C c * t = g*k + l*j := he.symm.trans (EuclideanDomain.gcd_eq_gcd_ab _ _)
  rw [ha,hb] at hk
  refine ⟨C c⁻¹*k,C c⁻¹*j,?_⟩
  apply mul_left_cancel₀ ht.ne_zero
  calc
    _ = C c⁻¹ * ((t*a)*k + (t*b)*j) := by ring
    _ = _ := by rw [← hk,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul,mul_one]

theorem interpolate (h : IsCoprime g l) {u v : K[X]}
    (hu : g ∣ u^2 - f) (hv : l ∣ v^2 - f) : ∃ m, g*l ∣ m^2 - f := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨u + a*g*(v-u),IsCoprime.mul_dvd ⟨a,b,he⟩
    (replace_ordinate hu ?_) (replace_ordinate hv ?_)⟩
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h' : a*g = 1 - b*l := eq_sub_of_add_eq he
  rw [h',show u+(1-b*l)*(v-u)-v = l*(b*(u-v)) by ring]
  exact dvd_mul_right _ _

end Polynomial

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}
variable {u v w : ℚ_[p][X]} {z z' : Fin 5 → SC}

def represented (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (z : Fin 5 → SC) : Prop :=
  ∃ u v, Reduced r d u v ∧ z = descent r d u

/-- Repeated residual intersections strictly lower degree until degree at most two. -/
theorem reduce_degree (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : u.Monic) (h : u ∣ v^2 - polynomial r d) : represented r d (descent r d u) := by
  induction u using (measure (fun g : ℚ_[p][X] => g.natDegree)).wf.induction generalizing v with
  | h u ih =>
    have hv := degree_modByMonic_lt v hu
    have he := replace_ordinate h (dvd_modByMonic_sub v u)
    by_cases ht : u.natDegree ≤ 2
    · exact ⟨u,_,⟨hu,ht,hv,he⟩,rfl⟩
    obtain ⟨w,c,hw,hc,hn,hk⟩ := residual_factor hu (quintic_degree r hd) (lt_of_not_ge ht) hv he
    rw [residual hr hd hc hu hw hk]
    exact ih w hn hw ((dvd_mul_left _ _).trans (scalar_divides hk))

/-- Common factors cancel in square classes, even if the two ordinates agree.
This proves addition on descent values and does not identify the two divisors. -/
theorem represented_add (hr : Function.Injective r) (hd : d ≠ 0)
    (h : represented r d z) (k : represented r d z') : represented r d (z+z') := by
  obtain ⟨u,v,hu,rfl⟩ := h
  obtain ⟨w,l,hw,rfl⟩ := k
  obtain ⟨t,a,b,ht,ha,hb,rfl,rfl,hc⟩ := common_factor hu.1 hw.1
  have hf := hu.2.2.2
  have hg := hw.2.2.2
  obtain ⟨m,hm⟩ := interpolate hc ((dvd_mul_left _ _).trans hf) ((dvd_mul_left _ _).trans hg)
  rw [descent_mul hr hd ht ha hf,descent_mul hr hd ht hb hg,add_add_add_comm,
    CharTwo.add_self_eq_zero,zero_add,← descent_mul hr hd ha hb hm]
  exact reduce_degree hr hd (ha.mul hb) hm

theorem represented_iff (hr : Function.Injective r) (hd : d ≠ 0) :
    represented r d z ↔ z ∈ divisorSpan r d := by
  refine ⟨fun hz => Submodule.subset_span hz,?_⟩
  have h0 : represented r d 0 := ⟨1,0,unit_data _ _,(unit_zero _ _).symm⟩
  intro hz
  induction hz using Submodule.span_induction with
  | mem a ha => exact ha
  | zero => exact h0
  | add a b _ _ ha hb => exact represented_add hr hd ha hb
  | smul c a _ ha =>
    rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide +kernel) c with rfl|rfl
    · rw [zero_smul]; exact h0
    rw [one_smul]; exact ha

theorem point_span_represented (hr : Function.Injective r) (hd : d ≠ 0)
    (hz : z ∈ image r d) : represented r d z :=
  (represented_iff hr hd).mpr (image_le hr hd hz)

end TwistCompatibility.Genus2.PadicGeneral.Mumford
