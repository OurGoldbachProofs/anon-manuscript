import TwistCompatibility.Elliptic.Boundary.EqJacobian

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Jacobian
open Matrix
open scoped Classical
open MvPolynomial (C X eval pderiv)
open TwistCompatibility.Upstream.Frequency

variable {K ι : Type} [Field K] [Fintype ι] {n k D : ℕ}

omit [Fintype ι] in
theorem degree (F : ι → MvPolynomial (Fin n) K) (hD : ∀ i, (F i).totalDegree ≤ D)
    (hn : k ≤ n) (I : Fin k → ι) (J : Fin (n-k) → Fin n) (a : Col K (n-k)) (i : Fin n) :
    (constraints F hn I J a i).totalDegree ≤ max D 1 := by
  obtain ⟨z,rfl⟩ := (split hn).symm.surjective i
  simp only [constraints,Function.comp_apply,Equiv.apply_symm_apply]
  rcases z with j|j
  · exact (hD _).trans (le_max_left _ _)
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    simp

omit [Fintype ι] in
theorem vanishing (F : ι → MvPolynomial (Fin n) K) (hn : k ≤ n)
    (I : Fin k → ι) (J : Fin (n-k) → Fin n) (a : Col K (n-k)) (x : Col K n)
    (hx : ∀ i, eval x (F i) = 0) (ha : x ∘ J = a)
    (i : Fin n) : eval x (constraints F hn I J a i) = 0 := by
  subst a
  obtain ⟨z,rfl⟩ := (split hn).symm.surjective i
  rcases z with j|j <;> simp [constraints,hx]

def factor (n k D r : ℕ) := (r^k * n^(n-k)) * (max D 1 + 1)^n

/-- Quantitative isolated-point estimate for a possibly rectangular
Jacobian. Completing with coordinate forms keeps the ambient polynomial
ring fixed and needs no differentiation of square roots. -/
theorem count [Fintype K] {S : Type} [Fintype S] (F : ι → MvPolynomial (Fin n) K)
    (hD : ∀ i, (F i).totalDegree ≤ D) (hn : k ≤ n)
    (x : S → Col K n) (hi : Function.Injective x) (hz : ∀ s i, eval (x s) (F i) = 0)
    (hr : ∀ s, k ≤ (jac F (x s)).rank) :
    Fintype.card S ≤ factor n k D (Fintype.card ι) * Fintype.card K ^ (n-k) := by
  choose I hI using fun s => choose_rows _ (hr s)
  choose J hJ using fun s => complete _ (hI s)
  let T := ((Fin k → ι) × (Fin (n-k) → Fin n)) × Col K (n-k)
  let f (s : S) : T := ((I s,J s),x s ∘ J s)
  have bound (t : T) : Fintype.card {s // f s = t} ≤ (max D 1 + 1)^n := by
    conv_rhs => rw [← Fintype.card_fin n]
    refine smoothFamilyBound (constraints F hn t.1.1 t.1.2 t.2) _ (degree F hD hn _ _ _)
      (fun s : {s // f s = t} => x s) (hi.comp Subtype.val_injective) ?_ ?_
    · rintro ⟨s,rfl⟩
      exact vanishing F hn (I s) (J s) _ _ (hz s) rfl
    · rintro ⟨s,rfl⟩
      exact full_rank F _ hn (I s) (J s) (hJ s) _
  refine (countByFibers f _ bound).trans ?_
  simp only [T,Col,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,factor]
  exact le_of_eq (by ring)

end TwistCompatibility.Elliptic.Boundary.EqNine.Jacobian
