import LogRankSignedRectangleAndTensorSystems.LrsEquality
import LogRankSignedRectangleAndTensorSystems.LrsCScale
import LogRankSignedRectangleAndTensorSystems.LrsSix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Signed Frobenius energy cannot distinguish a constant table from identity.
noncomputable def signEnergy {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℝ :=
  ∑ i, ∑ j, (1 - 2 * M i j) ^ 2

theorem binary_energy {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (h : Binary M) : signEnergy M = Fintype.card X * (Fintype.card Y : ℝ) := by
  have he (i : X) (j : Y) : (1 - 2 * M i j)^2 = 1 := by
    rcases h i j with u|u <;> norm_num [u]
  simp [signEnergy, he]

theorem frobenius_wall (k : ℕ) :
    ∃ n : ℕ, ∃ M N : Matrix (Fin n) (Fin n) ℝ,
      Binary M ∧ Binary N ∧ signEnergy M = signEnergy N ∧ k ≤ D M ∧ D N = 0 := by
  obtain ⟨n,M,h,_,hd⟩ := discrepancy_wall k
  have hz : Binary (0 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ => .inl rfl
  refine ⟨n,M,0,h,hz,(binary_energy h).trans (binary_energy hz).symm,hd,?_⟩
  exact Nat.eq_zero_of_le_zero (D_le (Can.constant false (by intros; rfl)))

-- A common strict halfspace may retain both lists although
-- the exact unit-margin bilinear classifier takes both signs there.
theorem halfspace_wall {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X] :
    ∃ u v : X → Option X → ℝ, ∃ w : Option X → ℝ,
      (∀ x, 0 < ∑ i, w i * u x i) ∧ (∀ y, 0 < ∑ i, w i * v y i) ∧
      (∀ x y, ∑ i, u x i * v y i = if x = y then (1 : ℝ) else -1) ∧
      ¬ ∃ c : ℝ, ∀ x y, ∑ i, u x i * v y i = c := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  let u := fun x (i : Option X) => i.elim (1 : ℝ) (fun j => if x = j then 1 else 0)
  let v := fun y (i : Option X) => i.elim (1 : ℝ) (fun j => if j = y then 0 else -2)
  have h (x y : X) : ∑ i, u x i * v y i = if x = y then (1 : ℝ) else -1 := by
    rw [Fintype.sum_option, Finset.sum_eq_single x]
    · by_cases e : x = y <;> norm_num [u,v,e]
    · intro j _ hj
      simp [u,Ne.symm hj]
    · simp
  refine ⟨u,v,fun i => i.elim 1 (fun _ => 0),?_,?_,h,?_⟩
  · simp [Fintype.sum_option,u]
  · simp [Fintype.sum_option,v]
  · rintro ⟨c,hc⟩
    have h1 := hc a a
    have h2 := hc a b
    simp only [h,ite_true] at h1
    simp only [h,hab,ite_false] at h2
    linarith

end LogRankSignedRectangleAndTensorSystems
