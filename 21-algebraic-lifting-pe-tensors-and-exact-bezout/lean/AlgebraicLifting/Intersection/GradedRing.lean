import AlgebraicLifting.MixedVolume.Hilbert
import AlgebraicLifting.MixedVolume.BlockSimplex

/-! # The multigraded ring of all lattice points
The label type is independent of the exponent type. One additional label
will supply an auxiliary simplex in every dimension. -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MixedVolume MvPolynomial Finset
open scoped Pointwise

variable {ι β K : Type} [Fintype β] [Field K]
  (P : β → MixedVolume.Poly ι)

def body (n : β →₀ ℕ) : Set (ι → ℝ) := ∑ j, (n j : ℝ) • (P j).body

theorem body_add (n k : β →₀ ℕ) : body P (n+k) = body P n + body P k := by
  unfold body
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [Finsupp.add_apply,Nat.cast_add,(P i).conv.add_smul (by positivity) (by positivity)]

theorem body_step (i : β) : body P (step i) = (P i).body := by
  classical
  rw [body,sum_eq_single i]
  · simp [step]
  · intro j _ h
    simp only [step,Finsupp.single_apply, ite_eq_right (Ne.symm h), Nat.cast_zero]
    exact Set.zero_smul_set (P j).nonempty
  · simp

theorem body_zero : body P 0 = 0 := by
  apply sum_eq_zero
  intro j _
  rw [Finsupp.zero_apply, Nat.cast_zero, Set.zero_smul_set (P j).nonempty]

theorem compact_body (n : β →₀ ℕ) : IsCompact (body P n) :=
  by
    classical
    unfold body
    generalize (univ : Finset β) = s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, ← Set.singleton_zero]; exact isCompact_singleton
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact ((P i).compact.smul _).add ih

theorem body_nonneg (n : β →₀ ℕ) : body P n ⊆ Set.Ici 0 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
  apply Set.mem_Ici.mpr
  apply sum_nonneg
  intro i hi
  obtain ⟨a,ha,e⟩ := Set.mem_smul_set.mp (hu hi)
  rw [← e]
  exact smul_nonneg (Nat.cast_nonneg _) (Set.mem_Ici.mp ((P i).pos ha))

def piece (K : Type) [Field K] (n : β →₀ ℕ) := MixedVolume.slice K (body P n)

theorem piece_mul {n k : β →₀ ℕ} {p q : MvPolynomial ι K}
    (hp : p ∈ piece P K n) (hq : q ∈ piece P K k) : p*q ∈ piece P K (n+k) := by
  rw [piece, body_add]
  exact mul_slice hp hq

theorem piece_step (i : β) : piece P K (step i) = MixedVolume.slice K (P i).body := by
  rw [piece, body_step]

abbrev Ambient (β ι K : Type) [Field K] := MvPolynomial β (MvPolynomial ι K)

def ring (K : Type) [Field K] : Subalgebra K (Ambient β ι K) where
  carrier := {a | ∀ n, (a : Ambient β ι K).coeff n ∈ piece P K n}
  zero_mem' n := by simp
  add_mem' {a b} ha hb n := by
    rw [AddMonoidAlgebra.coeff_add]
    exact (piece P K n).add_mem (ha n) (hb n)
  mul_mem' {a b} ha hb n := by
    classical
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro m hm
    exact (mem_antidiagonal.mp hm) ▸ piece_mul P (ha m.1) (hb m.2)
  algebraMap_mem' c n := by
    classical
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Ambient β ι K),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, coeff_C]
    split
    · subst n
      rw [piece, body_zero, MixedVolume.mem_slice]
      intro a ha
      rw [← monomial_zero'] at ha
      obtain rfl := mem_singleton.mp (support_monomial_subset ha)
      change embed (0 : ι →₀ ℕ) = 0
      ext; simp [embed]
    exact Submodule.zero_mem _

def tag {n : β →₀ ℕ} {p : MvPolynomial ι K} (h : p ∈ piece P K n) :
    ring P K := by
  classical
  refine ⟨monomial n p, fun m => ?_⟩
  rw [coeff_monomial]
  split
  · subst m; exact h
  exact Submodule.zero_mem _

def row {i : β} {p : MvPolynomial ι K} (h : p ∈ MixedVolume.slice K (P i).body) :
    ring P K := tag P (n := step i) (p := p) (by rw [piece_step]; exact h)

theorem tag_mul {n k : β →₀ ℕ} {p q : MvPolynomial ι K}
    (hp : p ∈ piece P K n) (hq : q ∈ piece P K k) :
    tag P hp * tag P hq = tag P (piece_mul P hp hq) :=
  Subtype.ext (monomial_mul_monomial ..)

variable [Fintype ι]

def ray (K : Type) [Field K] (i : β) (u : (P i).verts) : ring P K :=
  row P (i := i) (atom_mem K (hull_mem u.property))

theorem finite_piece (K : Type) [Field K] (n : β →₀ ℕ) : FiniteDimensional K (piece P K n) :=
  finite_slice _ (compact_body P n)

end AlgebraicLifting.Intersection.Graded
