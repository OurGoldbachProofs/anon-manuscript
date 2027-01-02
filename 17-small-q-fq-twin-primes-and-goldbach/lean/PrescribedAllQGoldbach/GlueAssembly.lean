module
public import PrescribedAllQGoldbach.Interfaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

theorem collectLocalInputs
    (criticalFibres : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (B J W : Polynomial K) (l : ℕ), B.Monic → Squarefree B → J ≠ 0 → W.degree < ↑(B.natDegree + l / 2) → Set.ncard {Z : Polynomial K | Z.degree < ↑(B.natDegree + l) ∧ Polynomial.derivative (B * J^2 * Z) = (J * W)^2} = Fintype.card K ^ ((l+1)/2))
    (roughSupport : ∀ (K : Type) [Field K] [Fintype K] , ∀ (F : Polynomial K) (y : ℕ), F ≠ 0 → 0 < y → Set.ncard {B : Polynomial K | B.Monic ∧ Squarefree B ∧ B ∣ F ∧ ∀ P : Polynomial K, Irreducible P → P ∣ B → y ≤ P.natDegree} ≤ 2 ^ (F.natDegree / y))
    (privateCubic : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (ψ : K → ℝ), ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ z, ψ z ≠ 1) → ∀ A B C D : K, A ≠ 0 → (∑ w : K, ψ (A*w^3+B*w^2+C*w+D))^2 ≤ 4 * (Fintype.card K : ℝ))
    (hankelTail : ∀ (K : Type) [Field K] [Fintype K] , ∀ (s : ℕ → K) (l h r : ℕ), r < min l h → (Matrix.of (fun (i : Fin l) (j : Fin h) => s (i.val + j.val))).rank ≤ r → ∃ e ≤ r, ∃ c : Fin e → K, ∀ j : ℕ, j + e < l + h - 1 - (r - e) → s (j+e) = ∑ i : Fin e, c i * s (j+i.val))
    (cubicJet : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], ∀ M B : Polynomial K, M.Monic → Squarefree M → 0 < M.natDegree → IsCoprime B M → Set.ncard {C : Polynomial K | C.degree < ↑(3*M.natDegree) ∧ M^3 ∣ B * Polynomial.derivative C - Polynomial.derivative B * C} = Fintype.card K ^ M.natDegree) :
    LocalInputs :=
  ⟨criticalFibres, roughSupport, privateCubic, hankelTail, cubicJet⟩

end
end PrescribedAllQGoldbach
