import AlgebraicLifting.MixedVolume.Minkowski
import AlgebraicLifting.Core.Exact

/-! # Graded families of polynomial spaces

The labels are separate from the exponents. In particular a product of
two pieces need only be contained in the piece with the sum of the labels. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial
open scoped Pointwise

variable {ι K : Type} [Field K]

def points (Q : Set (ι → ℝ)) : Set (ι →₀ ℕ) := {e | embed e ∈ Q}

def slice (K : Type) [Field K] (Q : Set (ι → ℝ)) :=
  restrictSupport K (points Q)

theorem mem_slice {Q : Set (ι → ℝ)} {p : MvPolynomial ι K} :
    p ∈ slice K Q ↔ ∀ e ∈ p.support, embed e ∈ Q := Iff.rfl

theorem mul_slice {U V : Set (ι → ℝ)} {p q : MvPolynomial ι K}
    (hp : p ∈ slice K U) (hq : q ∈ slice K V) : p * q ∈ slice K (U + V) := by
  classical
  rw [mem_slice] at *
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  change embed ((a : ι → ℕ) + (b : ι → ℕ)) ∈ _
  rw [embed_add]
  exact Set.add_mem_add (hp a ha) (hq b hb)

variable [Fintype ι]

def pointEquiv (Q : Set (ι → ℝ)) : points Q ≃ {x : ι → ℕ // embed x ∈ Q} :=
  Finsupp.equivFunOnFinite.subtypeEquiv (fun _ => Iff.rfl)

theorem slice_rank (K : Type) [Field K] (Q : Set (ι → ℝ)) :
    Module.finrank K (slice K Q) = latticeCount Q :=
  (Module.finrank_eq_nat_card_basis (basisRestrictSupport K (points Q))).trans
    (Nat.card_congr (pointEquiv Q))

theorem finite_points {Q : Set (ι → ℝ)} (hc : IsCompact Q) : Finite (points Q) := by
  have := latticeFinite hc
  exact Finite.of_equiv _ (pointEquiv Q).symm

theorem finite_slice (K : Type) [Field K] {Q : Set (ι → ℝ)} (hc : IsCompact Q) :
    Module.Finite K (slice K Q) := by
  have := finite_points hc
  exact Module.Finite.of_basis (basisRestrictSupport K (points Q))

def atom (K : Type) [Field K] (x : ι → ℕ) : MvPolynomial ι K :=
  Core.term (Finsupp.equivFunOnFinite.symm x)

theorem atom_mem (K : Type) [Field K] {Q : Set (ι → ℝ)} {x : ι → ℕ}
    (hx : embed x ∈ Q) : atom K x ∈ slice K Q := by
  apply (monomial_mem_restrictSupport K).mpr
  left
  change embed (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm x)) ∈ Q
  rwa [Equiv.apply_symm_apply]

theorem atom_add (K : Type) [Field K] (x y : ι → ℕ) :
    atom K (x+y) = atom K x * atom K y := by
  simp only [atom,Core.term,monomial_mul_monomial,one_mul]
  rw [show Finsupp.equivFunOnFinite.symm (x+y) = Finsupp.equivFunOnFinite.symm x +
    Finsupp.equivFunOnFinite.symm y by ext; simp]

theorem slice_le {Q : Set (ι → ℝ)} {J : Submodule K (MvPolynomial ι K)}
    (h : ∀ x : ι → ℕ, embed x ∈ Q → atom K x ∈ J) : slice K Q ≤ J := by
  rw [slice,restrictSupport_eq_span,Submodule.span_le]
  rintro _ ⟨e,he,rfl⟩
  change monomial e 1 ∈ J
  simpa only [atom,Core.term,Equiv.symm_apply_apply] using h (Finsupp.equivFunOnFinite e) he

abbrev Family (ι K : Type) [Field K] := (ι →₀ ℕ) → Submodule K (MvPolynomial ι K)

def space (K : Type) [Field K] (P : ι → Poly ι) (B : Set (ι → ℝ)) : Family ι K :=
  fun n => slice K (cell P B n)

def Stable (P : ι → Poly ι) (J : Family ι K) : Prop :=
  ∀ (i : ι) (g : MvPolynomial ι K), g ∈ slice K (P i).body →
    ∀ (n : ι →₀ ℕ) (p : MvPolynomial ι K), p ∈ J n → g * p ∈ J (n + step i)

theorem stable_space (K : Type) [Field K] (P : ι → Poly ι) (B : Set (ι → ℝ)) :
    Stable P (space K P B) := by
  intro i g hg n p hp
  rw [space,cell_step,mul_comm]
  exact mul_slice hp hg

omit [Fintype ι] in
theorem pred_step {n : ι →₀ ℕ} {i : ι} (hi : 0 < n i) :
    n - step i + step i = n :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)

omit [Fintype ι] in
theorem step_degree (n : ι →₀ ℕ) (i : ι) : Finsupp.degree (n + step i) = Finsupp.degree n + 1 := by
  rw [map_add,step,Finsupp.degree_single]

end AlgebraicLifting.MixedVolume
