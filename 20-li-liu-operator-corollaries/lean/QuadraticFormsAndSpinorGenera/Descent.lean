import QuadraticFormsAndSpinorGenera.Cassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Polynomial anisotropy and clearing denominators. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
variable {F : Type*} [Field F] {a : ι → F}

theorem top_coeff (x : ι → F[X]) (n : ℕ) (hn : ∀ i, (x i).natDegree ≤ n) :
    (diag (C ∘ a) x).coeff (n+n) = diag a (fun i => (x i).coeff n) := by
  unfold diag
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, coeff_C_mul, sq,
    coeff_mul_add_eq_of_natDegree_le (hn i) (hn i)]

theorem degree_bound (ha : Anis a) (x : ι → F[X]) {k : ℕ}
    (hk : (diag (C ∘ a) x).natDegree ≤ k+k) (j : ι) : (x j).natDegree ≤ k := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (x i).natDegree)
    ⟨j, Finset.mem_univ _⟩
  apply le_trans (hi j (Finset.mem_univ _))
  by_contra! h
  have htop := top_coeff (a := a) x (x i).natDegree (fun l => hi l (Finset.mem_univ _))
  rw [coeff_eq_zero_of_natDegree_lt (hk.trans_lt (add_lt_add h h))] at htop
  have hz : (x i).leadingCoeff = 0 := congrFun (ha _ htop.symm) i
  have hn := leadingCoeff_eq_zero.mp hz
  simp [hn] at h

theorem anis_polynomial (ha : Anis a) : Anis (C ∘ a) := by
  intro x hx
  have hb := degree_bound ha x (k := 0) (by simp [hx])
  have htop := top_coeff (a := a) x 0 hb
  rw [hx, coeff_zero] at htop
  funext i
  have hi : (x i).coeff 0 = 0 := congrFun (ha _ htop.symm) i
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hb i)), hi]
  exact map_zero _

theorem clear_denominator (a : ι → F) (x : ι → RatFunc F) (f : F[X])
    (hx : diag (algebraMap F (RatFunc F) ∘ a) x = algebraMap F[X] (RatFunc F) f) :
    ∃ (d : F[X]) (y : ι → F[X]), d ≠ 0 ∧
      (∀ i, algebraMap F[X] (RatFunc F) (y i) = algebraMap F[X] (RatFunc F) d * x i) ∧
      diag (C ∘ a) y = d^2 * f := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite F[X]⁰ x
  have hd' (i : ι) : ∃ y : F[X], algebraMap F[X] (RatFunc F) y =
      algebraMap F[X] (RatFunc F) d * x i := by
    rw [← Algebra.smul_def]
    exact hd i
  choose y hy using hd'
  refine ⟨d, y, mem_nonZeroDivisors_iff_ne_zero.mp d.property, hy, ?_⟩
  apply RatFunc.algebraMap_injective F
  rw [map_diag, map_mul, map_pow, ← hx, ← scale]
  congr 1
  exact funext hy

theorem anis_rational (ha : Anis a) : Anis (algebraMap F (RatFunc F) ∘ a) := by
  intro x hx
  obtain ⟨d,y,hd,hy,he⟩ := clear_denominator a x 0 (by rw [map_zero, hx])
  have hz := anis_polynomial ha y (by rw [he,mul_zero])
  funext i
  have h := hy i
  rw [hz, Pi.zero_apply, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (RatFunc.algebraMap_ne_zero hd)

theorem reflection_step (a : ι → R) (x r : ι → R) (d f : R)
    (h : diag a (fun i => d * x i + 1 * r i) = d^2 * f) :
    ∃ g : R, diag a r = d * g ∧
      diag a (fun i => g * x i + (diag a x - f) * r i) = g^2 * f := by
  rw [expand] at h
  let g := d * (f - diag a x) - 2 * pair a x r
  have hr : diag a r = d * g := by
    dsimp only [g]
    linear_combination h
  refine ⟨g, hr, ?_⟩
  rw [expand, hr]
  dsimp only [g]
  ring

/-- Orthogonal complements are preserved while eliminating a variable. -/
def Orth (a : ι → R) (U : Set (ι → R)) (x : ι → R) : Prop :=
  ∀ u ∈ U, pair a u x = 0

def extSet {S : Type*} [CommRing S] (e : R →+* S) (U : Set (ι → R)) : Set (ι → S) :=
  (fun u => e ∘ u) '' U

variable {U : Set (ι → F)}

theorem orth_linear {a : ι → R} {U : Set (ι → R)} {x y : ι → R}
    (hx : Orth a U x) (hy : Orth a U y) (c d : R) :
    Orth a U (fun i => c * x i + d * y i) := by
  intro u hu
  rw [pair_linear, hx u hu, hy u hu]
  ring

theorem orth_division (x r : ι → F[X]) (d : F[X]) (hd : d ≠ 0)
    (hn : d.natDegree ≠ 0) (hr : ∀ i, (r i).natDegree < d.natDegree)
    (ho : Orth (C ∘ a) (extSet C U) (fun i => d * x i + 1 * r i)) :
    Orth (C ∘ a) (extSet C U) x ∧ Orth (C ∘ a) (extSet C U) r := by
  have hh (u : ι → F[X]) (hu : u ∈ extSet C U) :
      pair (C ∘ a) u x = 0 ∧ pair (C ∘ a) u r = 0 := by
    obtain ⟨v, hv, rfl⟩ := hu
    have h := ho (C ∘ v) ⟨v, hv, rfl⟩
    rw [pair_linear, one_mul] at h
    have hdeg : (pair (C ∘ a) (C ∘ v) r).natDegree ≤ d.natDegree - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      simp only [Function.comp_apply, ← map_mul]
      apply (natDegree_C_mul_le _ _).trans
      have := hr i
      omega
    by_cases he : pair (C ∘ a) (C ∘ v) x = 0
    · exact ⟨he, by simpa [he] using h⟩
    rw [show pair (C ∘ a) (C ∘ v) r = -(d * pair (C ∘ a) (C ∘ v) x) by
      linear_combination h, natDegree_neg, natDegree_mul hd he] at hdeg
    omega
  exact ⟨fun u hu => (hh u hu).1, fun u hu => (hh u hu).2⟩

theorem descent (ha : Anis a) (f d : F[X]) (y : ι → F[X])
    (hd : d ≠ 0) (hy : diag (C ∘ a) y = d^2 * f)
    (ho : Orth (C ∘ a) (extSet C U) y) :
    ∃ x : ι → F[X], diag (C ∘ a) x = f ∧ Orth (C ∘ a) (extSet C U) x := by
  induction heq : d.natDegree using Nat.strong_induction_on generalizing d y with
  | ind n ih =>
    by_cases hn : n = 0
    · have hh := eq_C_of_natDegree_eq_zero (heq.trans hn)
      have hc : d.coeff 0 ≠ 0 := by
        intro he
        exact hd (hh.trans (by rw [he, map_zero]))
      refine ⟨fun i => C ((d.coeff 0)⁻¹) * y i, ?_, ?_⟩
      · rw [scale, hy, ← mul_assoc, ← mul_pow, show C ((d.coeff 0)⁻¹) * d = 1 by
          conv => lhs; rhs; rw [hh]
          rw [← map_mul, inv_mul_cancel₀ hc, map_one], one_pow, one_mul]
      · simpa only [zero_mul,add_zero] using orth_linear ho ho (C ((d.coeff 0)⁻¹)) 0
    let x := fun i => y i / d
    let r := fun i => y i % d
    have hde : (fun i => d * x i + 1 * r i) = y := by
      funext i
      rw [one_mul]
      exact EuclideanDomain.div_add_mod _ _
    obtain ⟨g, hg, hg'⟩ := reflection_step (C ∘ a) x r d f (by rw [hde, hy])
    have hn' : d.natDegree ≠ 0 := by rwa [heq]
    have hr (i : ι) : (r i).natDegree < d.natDegree := natDegree_mod_lt (y i) hn'
    obtain ⟨ox,or'⟩ := orth_division (a := a) (U := U) x r d hd hn' hr (by rwa [hde])
    by_cases h : g = 0
    · have hz := anis_polynomial ha r (by rw [hg, h, mul_zero])
      refine ⟨x, mul_left_cancel₀ (pow_ne_zero 2 hd) ?_, ox⟩
      rw [hz] at hde
      simp only [Pi.zero_apply, mul_zero, add_zero] at hde
      rw [← scale, hde, hy]
    have hdeg : (diag (C ∘ a) r).natDegree ≤ (n-1)+(n-1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      apply (natDegree_C_mul_le _ _).trans
      rw [sq]
      exact natDegree_mul_le_of_le (by have := hr i; omega) (by have := hr i; omega)
    rw [hg, natDegree_mul hd h, heq] at hdeg
    exact ih g.natDegree (by omega) g _ h hg' (orth_linear ox or' _ _) rfl

theorem orth_representation (ha : Anis a) (f : F[X])
    (x : ι → RatFunc F) (hx : diag (algebraMap F (RatFunc F) ∘ a) x =
      algebraMap F[X] (RatFunc F) f)
    (ho : Orth (algebraMap F (RatFunc F) ∘ a) (extSet (algebraMap F (RatFunc F)) U) x) :
    ∃ y : ι → F[X], diag (C ∘ a) y = f ∧ Orth (C ∘ a) (extSet C U) y := by
  obtain ⟨d,y,hd,hy,he⟩ := clear_denominator a x f hx
  refine descent ha f d y hd he ?_
  rintro _ ⟨u, hu, rfl⟩
  have h := ho _ ⟨u, hu, rfl⟩
  apply RatFunc.algebraMap_injective F
  rw [map_pair, map_zero, show algebraMap F[X] (RatFunc F) ∘ y =
    (fun i => algebraMap F[X] (RatFunc F) d * x i) from funext hy]
  have ht := pair_linear (algebraMap F (RatFunc F) ∘ a)
    (algebraMap F (RatFunc F) ∘ u) x x (algebraMap F[X] (RatFunc F) d) 0
  rw [h] at ht
  simp only [zero_mul, add_zero, mul_zero] at ht
  exact ht

theorem representation (ha : Anis a) (f : F[X]) :
    (∃ x : ι → RatFunc F, diag (algebraMap F (RatFunc F) ∘ a) x =
      algebraMap F[X] (RatFunc F) f) ↔ ∃ y : ι → F[X], diag (C ∘ a) y = f := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := orth_representation (U := ∅) ha f x hx (by simp [Orth,extSet])
    exact ⟨y,hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨algebraMap F[X] (RatFunc F) ∘ y, (map_diag (algebraMap F[X] (RatFunc F)) (C ∘ a) y).symm⟩

end Cassels
end QuadraticFormsAndSpinorGenera
