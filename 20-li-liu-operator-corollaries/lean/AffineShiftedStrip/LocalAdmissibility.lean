import AffineShiftedStrip.SeriesInfinite
import AffineShiftedStrip.DensityBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Places
open Singular Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] (s : Finset (Place K))

theorem nonbinary {h : K[X]} (hh : h ≠ 0) (hq : 2 < Fintype.card K)
    (hs : ∀ P, deg P ≤ max 1 h.natDegree → P ∈ s) : ordinaryInf h = globalB s h := by
  have he : missing (normOn s) (divOn s h) = 0 :=
    (missing_zero _ _).mpr (fun i hi => False.elim (hq.ne' (two_degree i.1 hi).1))
  rw [criterion s hh hs,ite_eq_left he]

def forced (h : K[X]) : K[X] :=
  ∏ i ∈ (twos (normOn s)).filter (fun i => ¬divOn s h i), i.1.1

theorem forced_monic (h : K[X]) : (forced s h).Monic :=
  monic_prod_of_monic _ _ (fun i _ => i.1.2.1)

theorem forced_degree (h : K[X]) :
    (forced s h).natDegree = missing (normOn s) (divOn s h) := by
  unfold forced missing
  rw [natDegree_prod_of_monic _ _ (fun i _ => i.1.2.1)]
  have he (i : s) (hi : i ∈ (twos (normOn s)).filter (fun i => ¬divOn s h i)) :
      i.1.1.natDegree = 1 := (two_degree i.1 (mem_filter.mp (mem_filter.mp hi).1).2).2
  rw [sum_congr rfl he]
  simp

theorem slope_degree (h c : K[X]) :
    (forced s (h*c)).natDegree ≤ (forced s h).natDegree ∧ (forced s h).natDegree ≤ 2 := by
  rw [forced_degree,forced_degree]
  unfold missing
  refine ⟨card_le_card ?_,(card_filter_le _ _).trans (two_count s)⟩
  intro i hi
  obtain ⟨ht,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ht,fun hd => he (dvd_mul_of_dvd_left hd _)⟩

theorem forced_coprime (h c : K[X]) : IsCoprime c (forced s (h*c)) := by
  apply IsCoprime.prod_right
  intro i hi
  exact (i.1.2.2.coprime_iff_not_dvd.mpr (fun e =>
    (mem_filter.mp hi).2 (dvd_mul_of_dvd_right e _))).symm

theorem forced_cover (h c D : K[X]) (hs : ∀ P, deg P = 1 → P ∈ s)
    (P : Place K) (hP : norm P = 2) (hpc : ¬P.1 ∣ c) :
    P.1 ∣ h * (forced s (h*c) * D) := by
  by_cases hp : P.1 ∣ h
  · exact dvd_mul_of_dvd_left hp _
  let i : s := ⟨P,hs P (two_degree P hP).2⟩
  have hn : ¬ divOn s (h*c) i := fun e => (P.2.2.prime.dvd_mul.mp e).elim hp hpc
  have hi : i ∈ (twos (normOn s)).filter (fun i => ¬divOn s (h*c) i) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hP⟩,hn⟩
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun k : s => k.1.1) hi) _) _

theorem forced_lower {h c D : K[X]} (hh : h ≠ 0) (hc : c ≠ 0) (hd : D ≠ 0)
    (hs : ∀ P, deg P ≤ max 1 (max c.natDegree (h.natDegree + (2 + D.natDegree))) → P ∈ s)
    (cop : IsCoprime c h) (copD : IsCoprime c D) :
    constantInf (norm (K := K)) * normPhi (normOn s) (divOn s h) *
        normPhi (normOn s) (divOn s c) ≤
      limitS norm (divides c) (divides (h * (forced s (h*c) * D))) := by
  have hn := (forced_monic s (h*c)).ne_zero
  apply slope_bound s hh hc (mul_ne_zero hn hd) _
    (cop.mul_right ((forced_coprime s h c).mul_right copD))
    (forced_cover s h c D (fun P he => hs P (by omega)))
  intro P hp
  rw [natDegree_mul hh (mul_ne_zero hn hd),natDegree_mul hn hd] at hp
  have hle := (slope_degree s (h*c) 1).2
  exact hs P (by omega)

section Binary
open BinaryDensity
variable (t : Finset (Place (ZMod 2)))

def linearPlace (b : ZMod 2) : Place (ZMod 2) :=
  ⟨linear b,monic_X_add_C b,linear_prime b⟩

theorem two_linear (b : ZMod 2) : norm (linearPlace b) = 2 := by
  have he : deg (linearPlace b) = 1 := linear_degree b
  simp [norm,sizes,he]

theorem exactly_two (ht : ∀ P, deg P = 1 → P ∈ t) :
    ∃ a b : t, a ≠ b ∧ a.1.1 = X ∧ b.1.1 = X+1 ∧ twos (normOn t) = {a,b} := by
  let a : t := ⟨linearPlace 0,ht _ (linear_degree _)⟩
  let b : t := ⟨linearPlace 1,ht _ (linear_degree _)⟩
  have ha : a.1.1 = X := by simp [a,linearPlace,linear]
  have hb : b.1.1 = X+1 := by simp [b,linearPlace,linear]
  have hne : a ≠ b := by
    intro e
    rw [e,hb] at ha
    exact one_ne_zero (add_left_cancel (ha.trans (add_zero _).symm))
  refine ⟨a,b,hne,ha,hb,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset (mem_filter.mpr ⟨mem_univ _,two_linear 0⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,two_linear 1⟩))
  · rw [card_pair hne]
    exact two_count t

theorem binary_test (ht : ∀ P, deg P = 1 → P ∈ t) (h : Poly) :
    missing (normOn t) (divOn t h) = 0 ↔ X ∣ h ∧ X+1 ∣ h := by
  obtain ⟨a,b,_,ha,hb,he⟩ := exactly_two t ht
  have ht' : missing (normOn t) (divOn t h) = 0 ↔ ∀ i ∈ twos (normOn t), divOn t h i := by
    simp [missing,card_eq_zero,Finset.ext_iff]
  rw [ht',he]
  simp [divOn,divides,ha,hb]

theorem binary_size {h : Poly} (hh : h ≠ 0)
    (ht : ∀ P, deg P ≤ max 1 h.natDegree → P ∈ t) :
    (0 < ordinaryInf h ↔ X ∣ h ∧ X+1 ∣ h) ∧
    (X ∣ h ∧ X+1 ∣ h → 4 * constantInf (norm (K := ZMod 2)) ≤ ordinaryInf h) := by
  have he (P : Place (ZMod 2)) (e : deg P = 1) := ht P (by omega)
  rw [← binary_test t he,criterion t hh ht]
  constructor
  · split
    · exact iff_of_true (globalB_pos t h) ‹_›
    · exact iff_of_false (lt_irrefl _) ‹_›
  · intro hm
    obtain ⟨a,b,hn,_,_,htw⟩ := exactly_two t he
    have hq (i : t) : 2 ≤ normOn t i := norm_ge i.1
    have hl := binary_lower _ hq (htw ▸ card_pair hn) (divOn t h) hm
    rw [admissibility _ hq,ite_eq_left hm] at hl
    rw [ite_eq_left hm,globalB]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (tail_bounds t).1.le)
    have hp := constant_pos _ hq
    change _ ≤ constantInf (norm (K := ZMod 2)) / primeConstant (normOn t) * _
    field_simp
    exact le_rfl

theorem irreducible_zero {h : Poly} (hi : Irreducible h) (hd : 2 ≤ h.natDegree) :
    ordinaryInf h = 0 := by
  let s₀ := table (ZMod 2) (max 1 h.natDegree)
  have hs (P : Place (ZMod 2)) (hp : deg P ≤ max 1 h.natDegree) : P ∈ s₀ :=
    (mem_table P _).mpr hp
  have hn := mt (binary_test s₀ (fun P he => hs P (by omega)) h).mp (irreducible_excluded hi hd)
  rw [criterion s₀ hi.ne_zero hs,ite_eq_right hn]

end Binary
end Places
end AffineShiftedStrip
