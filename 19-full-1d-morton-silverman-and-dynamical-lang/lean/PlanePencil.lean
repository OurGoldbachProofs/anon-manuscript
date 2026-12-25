import PlaneWeights
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PlanePencil

section Orbits
open Function
variable {C X : Type*} {g : C → C} {a b c : C}

/-- A common time is essential. Intersections of distinct phases
are still allowed to contain a periodic point. -/
def Sync (g : C → C) (a b : C) : Prop := ∃ n : ℕ, g^[n] a = g^[n] b

theorem Sync.later {n : ℕ} (h : g^[n] a = g^[n] b) {m : ℕ} (hm : n ≤ m) :
    g^[m] a = g^[m] b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm n, iterate_add_apply, iterate_add_apply, h]

theorem Sync.trans (h : Sync g a b) (k : Sync g b c) : Sync g a c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨i + j, (Sync.later hi (Nat.le_add_right i j)).trans
    (Sync.later hj (Nat.le_add_left j i))⟩

theorem Sync.symm (h : Sync g a b) : Sync g b a := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩

theorem sync_equivalence (g : C → C) : Equivalence (Sync g) :=
  ⟨fun _ => ⟨0, rfl⟩, Sync.symm, Sync.trans⟩

theorem sync_iff_later : Sync g a b ↔ ∃ n : ℕ, ∀ m ≥ n, g^[m] a = g^[m] b := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun _ hm => Sync.later hn hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn n le_rfl⟩

theorem sync_shift_iff (j : ℕ) : Sync g (g^[j] a) (g^[j] b) ↔ Sync g a b := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + j, by rw [iterate_add_apply, iterate_add_apply, hn]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← iterate_add_apply, ← iterate_add_apply]
    exact Sync.later hn (Nat.le_add_right _ _)

theorem periodic_sync_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (ha : IsPeriodicPt g r a) (hb : IsPeriodicPt g s b) : Sync g a b ↔ a = b := by
  constructor
  · rintro ⟨n, hn⟩
    have he := Sync.later hn (Nat.le_mul_of_pos_left n (Nat.mul_pos hr hs))
    have h₁ := ((ha.mul_const s).mul_const n).eq
    have h₂ := ((hb.const_mul r).mul_const n).eq
    exact h₁.symm.trans (he.trans h₂)
  · rintro rfl
    exact ⟨0, rfl⟩

theorem unique_sync {ι : Type*} {u : ι → C}
    (h : Pairwise fun i j => ¬Sync g (u i) (u j)) {i j : ι}
    (hi : Sync g a (u i)) (hj : Sync g a (u j)) : i = j := by
  by_contra hne
  exact h hne (hi.symm.trans hj)

def Preperiodic (g : C → C) (a : C) : Prop :=
  ∃ i j : ℕ, i < j ∧ g^[i] a = g^[j] a

theorem preperiodic_iff_finite :
    Preperiodic g a ↔ (Set.range fun n : ℕ => g^[n] a).Finite := by
  constructor
  · rintro ⟨i, j, hij, he⟩
    apply ((Finset.range j).finite_toSet.image fun n => g^[n] a).subset
    rintro _ ⟨n, rfl⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < j
      · exact ⟨n, Finset.mem_range.mpr hn, rfl⟩
      have he' : g^[n] a = g^[n - j + i] a := by
        rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel (le_of_not_gt hn)]
      dsimp only
      rw [he']
      exact ih _ (by omega)
  · intro hf
    by_contra h
    apply Set.infinite_range_of_injective (f := fun n : ℕ => g^[n] a) _ hf
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h ⟨i, j, hlt, he⟩
    · exact h ⟨j, i, hgt, he.symm⟩

theorem iterate_mem {f : X → X} {U : C → Set X}
    (hf : ∀ c, Set.MapsTo f (U c) (U (g c))) {x : X} (hx : x ∈ U a)
    (n : ℕ) : f^[n] x ∈ U (g^[n] a) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact hf _ ih

/-- Applies to irreducible curves via the map on curves and containment
of forward images. The only geometric input here is finiteness of each
intersection of two distinct curves. -/
theorem intersection_preperiodic {f : X → X} {U : C → Set X}
    (hf : ∀ c, Set.MapsTo f (U c) (U (g c)))
    (hfin : ∀ c d, c ≠ d → (U c ∩ U d).Finite)
    (ha : Preperiodic g a) (hb : Preperiodic g b) (hs : ¬Sync g a b)
    {x : X} (hx : x ∈ U a ∩ U b) : Preperiodic f x := by
  let v := fun n : ℕ => (g^[n] a, g^[n] b)
  have hv : (Set.range v).Finite := by
    apply ((preperiodic_iff_finite.mp ha).prod (preperiodic_iff_finite.mp hb)).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩
  have hi : (⋃ p ∈ Set.range v, U p.1 ∩ U p.2).Finite := by
    apply hv.biUnion
    rintro _ ⟨n, rfl⟩
    exact hfin _ _ (fun he => hs ⟨n, he⟩)
  apply preperiodic_iff_finite.mpr
  apply hi.subset
  rintro _ ⟨n, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨v n, ⟨n, rfl⟩, iterate_mem hf hx.1 n, iterate_mem hf hx.2 n⟩
end Orbits

section Wedge
open MvPolynomial
variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- Multiplication by the variable restores the lost degree without
introducing any new monomial in the support. -/
theorem pderiv_degree (i : σ) (f : MvPolynomial σ R) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  by_cases h : pderiv i f = 0
  · simp [h]
  have ht : (X i * pderiv i f).totalDegree ≤ f.totalDegree := by
    conv_lhs => rw [as_sum f, map_sum, Finset.mul_sum]
    apply totalDegree_finsetSum_le
    intro s hs
    rw [X_mul_pderiv_monomial]
    exact (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) h, totalDegree_X] at ht
  omega

noncomputable def numerator (i : σ) (F G : MvPolynomial σ R) : MvPolynomial σ R :=
  F * pderiv i G - G * pderiv i F

noncomputable def wedge (i j : σ) (F G H K : MvPolynomial σ R) : MvPolynomial σ R :=
  numerator i F G * numerator j H K - numerator j F G * numerator i H K

theorem numerator_degree (i : σ) {F G : MvPolynomial σ R} {l : ℕ} (hl : 0 < l)
    (hF : F.totalDegree ≤ l) (hG : G.totalDegree ≤ l) :
    (numerator i F G).totalDegree ≤ 2 * l - 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    have := pderiv_degree i G
    omega
  · apply (totalDegree_mul _ _).trans
    have := pderiv_degree i F
    omega

theorem degree_arithmetic {l d : ℕ} (hl : 0 < l) (hd : 0 < d) :
    (2 * l - 1) + (2 * d * l - 1) = 2 * l * (d + 1) - 2 ∧
      2 * l * (d + 1) - 2 < 2 * l * (d + 1) := by
  rw [show 2 * l * (d + 1) = 2 * d * l + 2 * l by ring]
  have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hd) hl
  omega

theorem wedge_degree (i j : σ) {F G H K : MvPolynomial σ R} {l d : ℕ}
    (hl : 0 < l) (hd : 0 < d)
    (hF : F.totalDegree ≤ l) (hG : G.totalDegree ≤ l)
    (hH : H.totalDegree ≤ d * l) (hK : K.totalDegree ≤ d * l) :
    (wedge i j F G H K).totalDegree ≤ 2 * l * (d + 1) - 2 := by
  rw [← (degree_arithmetic hl hd).1, mul_assoc 2 d l]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (numerator_degree i hl hF hG)
      (numerator_degree j (Nat.mul_pos hd hl) hH hK)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (numerator_degree j hl hF hG)
      (numerator_degree i (Nat.mul_pos hd hl) hH hK))))

theorem card_le_product_degree {ι : Type*} {u : ι → MvPolynomial σ R}
    (s : Finset ι) (hu : ∀ a, 0 < (u a).totalDegree) :
    s.card ≤ (∏ a ∈ s, u a).totalDegree := by
  classical
  have hn (a : ι) : u a ≠ 0 := by
    intro he
    have := hu a
    rw [he, totalDegree_zero] at this
    exact lt_irrefl _ this
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      totalDegree_mul_of_isDomain (hn _) (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))]
    exact (Nat.add_le_add (hu a) ih).trans' (by omega)

/-- Distinct nonconstant relatively prime factors of the cleared wedge
force its vanishing once their number exceeds the degree bound. -/
theorem vanishing [UniqueFactorizationMonoid R] {ι : Type*} [Fintype ι] (i j : σ)
    {F G H K : MvPolynomial σ R} {l d : ℕ} (hl : 0 < l) (hd : 0 < d)
    (hF : F.totalDegree ≤ l) (hG : G.totalDegree ≤ l)
    (hH : H.totalDegree ≤ d * l) (hK : K.totalDegree ≤ d * l)
    (u : ι → MvPolynomial σ R) (hu : ∀ a, 0 < (u a).totalDegree)
    (hc : Pairwise fun a b => IsRelPrime (u a) (u b))
    (hdiv : ∀ a, u a ∣ wedge i j F G H K)
    (hn : 2 * l * (d + 1) - 2 < Fintype.card ι) : wedge i j F G H K = 0 := by
  by_contra hw
  have hp : (∏ a, u a) ∣ wedge i j F G H K := Fintype.prod_dvd_of_isRelPrime hc hdiv
  have ht := (card_le_product_degree Finset.univ hu).trans
    (totalDegree_le_of_dvd_of_isDomain hp hw)
  rw [Finset.card_univ] at ht
  exact hn.not_ge (ht.trans (wedge_degree i j hl hd hF hG hH hK))
end Wedge

#print axioms Sync.later
#print axioms Sync.trans
#print axioms Sync.symm
#print axioms sync_equivalence
#print axioms sync_iff_later
#print axioms sync_shift_iff
#print axioms periodic_sync_iff
#print axioms unique_sync
#print axioms preperiodic_iff_finite
#print axioms iterate_mem
#print axioms intersection_preperiodic
#print axioms pderiv_degree
#print axioms numerator_degree
#print axioms degree_arithmetic
#print axioms wedge_degree
#print axioms card_le_product_degree
#print axioms vanishing
end PlanePencil
