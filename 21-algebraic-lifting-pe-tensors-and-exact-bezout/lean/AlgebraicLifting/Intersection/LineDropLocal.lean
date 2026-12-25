import AlgebraicLifting.Intersection.LineDropCut

/-! # Removing an invertible factor at the counted points -/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset
variable {K : Type} [Field K]

def pair (a : K) (p : Bivar K) : Fin 2 → Bivar K := ![X 0 - C a,p]

theorem pair_mem (I : Ideal (Bivar K)) (a : K) (p : Bivar K) :
    (∀ i, pair a p i ∈ I) ↔ X 0 - C a ∈ I ∧ p ∈ I := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rintro ⟨h₁,h₂⟩ i
    fin_cases i
    · exact h₁
    · exact h₂

theorem replace_pair {a : K} {p q : Bivar K} {r : ℕ}
    (h : p - X 1 ^ r * q ∈ Ideal.span {X 0 - C a}) (I : Ideal (Bivar K))
    (hu : X 1 ^ r * q ∈ I → q ∈ I) :
    (∀ i, pair a p i ∈ I) ↔ (∀ i, pair a q i ∈ I) := by
  rw [pair_mem,pair_mem]
  apply and_congr_right
  intro hi
  have hle : Ideal.span {X 0 - C a} ≤ I := by rwa [Ideal.span_singleton_le_iff_mem]
  have hd := hle h
  exact ⟨fun hp => hu (by simpa using I.sub_mem hp hd),
    fun hq => by simpa using I.add_mem hd (I.mul_mem_left (X 1 ^ r) hq)⟩

theorem replace_prime {a : K} {p q : Bivar K} {r : ℕ}
    (h : p - X 1 ^ r * q ∈ Ideal.span {X 0 - C a}) {z : Fin 2 → K} (hz : z 1 ≠ 0)
    (I : Ideal (Bivar K)) (hi : I.IsPrime) (hle : I ≤ pointIdeal z) :
    (∀ i, pair a p i ∈ I) ↔ (∀ i, pair a q i ∈ I) := by
  apply replace_pair h
  intro hm
  apply (hi.mem_or_mem hm).resolve_left
  intro hx
  have he : eval z (X 1) = 0 := hle (hi.mem_of_pow_mem r hx)
  exact hz ((eval_X _).symm.trans he)

theorem isolated_replace {a : K} {p q : Bivar K} {r : ℕ}
    (h : p - X 1 ^ r * q ∈ Ideal.span {X 0 - C a}) {z : Fin 2 → K} (hz : z 1 ≠ 0)
    (hi : IsIsolatedZero (pair a p) z) : IsIsolatedZero (pair a q) z := by
  refine ⟨(replace_prime h hz _ (pointIdeal_prime z) le_rfl).mp hi.1,?_⟩
  intro I hI hf hle
  exact hi.2 I hI ((replace_prime h hz I hI hle).mpr hf) hle

theorem multiplicity_replace {a : K} {p q : Bivar K} {r : ℕ}
    (h : p - X 1 ^ r * q ∈ Ideal.span {X 0 - C a}) {z : Fin 2 → K} (hz : z 1 ≠ 0) :
    multiplicity (pair a p) z = multiplicity (pair a q) z := by
  let φ := algebraMap (Bivar K) (pointRing z)
  have hu : IsUnit (φ (X 1)) :=
    IsLocalization.map_units (pointRing z) (⟨X 1,by
      change eval z (X 1) ≠ 0
      rwa [eval_X]⟩ : (pointIdeal z).primeCompl)
  have hi : equationIdeal (pair a p) z = equationIdeal (pair a q) z := by
    apply eq_of_forall_ge_iff
    intro I
    simp only [equationIdeal,Ideal.map_le_iff_le_comap,Ideal.span_le,Set.range_subset_iff]
    apply replace_pair h (I.comap φ)
    intro hm
    rw [Ideal.mem_comap,map_mul,map_pow] at hm
    exact (I.unit_mul_mem_iff_mem (hu.pow r)).mp hm
  unfold MixedVolume.multiplicity localIntersection
  rw [hi]

theorem degree_multiplicity_loss (p : Bivar K) (x : Fin 2 → K) {D t r : ℕ}
    (ht : t = 0 ∧ r = 1 ∨ t = D ∧ r = 0) (hd : ∀ e ∈ p.support, e 1 ≤ D)
    (hx : x 1 ≠ 0) (he : eval x (horizontal p t) = 0)
    (Z : Finset (Fin 2 → K)) (hz : ∀ z ∈ Z, z 1 ≠ 0)
    (hi : ∀ z ∈ Z, IsIsolatedZero (pair (x 0) p) z) :
    ∑ z ∈ Z, multiplicity (pair (x 0) p) z ≤ D-1 := by
  have h := cut_relation p x (r := r) (ht.imp_right And.right) hx he
  let q := cut p t r (x 0)
  have hdeg (i : Fin 2) : (pair (x 0) q i).totalDegree ≤ ![1,D-1] i := by
    fin_cases i
    · change (X 0 - C (x 0) : Bivar K).totalDegree ≤ 1
      exact (totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_C]; decide)
    exact cut_degree p _ ht hd
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hZ =>
    multiplicity_replace h (hz z hZ))) ?_
  have hmul := multiplicityBezout (pair (x 0) q) ![1,D-1] hdeg Z
    (fun z hZ => isolated_replace h (hz z hZ) (hi z hZ))
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul] using hmul

end AlgebraicLifting.Intersection.Drop
