import CondensedAnalytic.LiquidTheory.FiniteCover

/-! A finite family of integral atoms is detected by the Dirac coordinates.
Coefficients may have either sign and points may coincide on closed sets. -/
noncomputable section
open CategoryTheory Limits LiquidNullSequence
namespace CondensedAnalytic.LiquidTheory.Atoms
local notation "S" => LiquidNullSequence.Seq

variable {I : Type} {T : LightProfinite.{0}}

def packet (s : Finset I) (z : I → ℤ) (a : I → (T ⟶ S)) : Fr T ⟶ P :=
  ∑ i ∈ s, z i • atom (a i)

lemma pull_packet (s : Finset I) (z : I → ℤ) (a : I → (T ⟶ S))
    {U : LightProfinite.{0}} (p : U ⟶ T) :
    FrMap p ≫ packet s z a = packet s z (fun i => p ≫ a i) := by
  simp only [packet, Preadditive.comp_sum, Preadditive.comp_zsmul, atom_pull]

lemma merge [DecidableEq I] (s : Finset I) (z : I → ℤ) (a : I → (T ⟶ S))
    {j : I} (hj : j ∈ s) (c : ℤ) :
    c • atom (a j) + packet s z a =
      packet s (fun k => (if k = j then c else 0) + z k) a := by
  unfold packet
  simp only [add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hi
    simp [hi]

lemma collision {s : Finset I} {z : I → ℤ} {a : I → (T ⟶ S)} {b : T ⟶ S}
    {c : ℤ} (hc : c ≠ 0) (h : (c • atom b + packet s z a) ≫ eta = 0) (x : T) :
    b x = OnePoint.infty ∨ ∃ j ∈ s, b x = a j x := by
  classical
  induction hx : b x using OnePoint.rec with
  | infty => exact .inl rfl
  | coe n =>
    right
    by_contra hn
    have hz : read x n (packet s z a ≫ eta) = 0 := by
      rw [packet, Preadditive.sum_comp, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : a j x ≠ OnePoint.some n := fun h' => hn ⟨j,hj,h'.symm⟩
      rw [Preadditive.zsmul_comp, map_zsmul, read_atom, ite_eq_right hj', smul_zero]
    have h₁ := congrArg (read x n) h
    rw [Preadditive.add_comp, map_add, hz, add_zero, map_zero,
      Preadditive.zsmul_comp, map_zsmul, read_atom, ite_eq_left hx] at h₁
    exact hc (by simpa using h₁)

theorem packet_separated (s : Finset I) (z : I → ℤ) (a : I → (T ⟶ S))
    (h : packet s z a ≫ eta = 0) : packet s z a = 0 := by
  classical
  induction s using Finset.induction_on generalizing T z with
  | empty => simp [packet]
  | @insert i s hi ih =>
    have eq : packet (insert i s) z a = z i • atom (a i) + packet s z a :=
      Finset.sum_insert hi
    rw [eq] at h ⊢
    by_cases hz : z i = 0
    · rw [hz, zero_smul, zero_add] at h ⊢
      exact ih _ _ h
    let u := z i • atom (a i) + packet s z a
    have hp {U : LightProfinite.{0}} (p : U ⟶ T) :
        FrMap p ≫ u = z i • atom (p ≫ a i) + packet s z (fun j => p ≫ a j) := by
      rw [show u = z i • atom (a i) + packet s z a from rfl, Preadditive.comp_add,
        Preadditive.comp_zsmul, atom_pull, pull_packet]
    have hzero {U : LightProfinite.{0}} (p : U ⟶ T) : (FrMap p ≫ u) ≫ eta = 0 :=
      (Category.assoc _ _ _).trans ((congrArg (FrMap p ≫ ·) h).trans comp_zero)
    suffices FrMap (𝟙 T) ≫ u = 0 by
      rwa [FrMap, CategoryTheory.Functor.map_id, Category.id_comp] at this
    apply union_cover u {x | a i x = OnePoint.infty}
      (isClosed_eq (ConcreteCategory.hom (a i)).continuous continuous_const) _ s
      (fun j => {x | a i x = a j x})
      (fun j => isClosed_eq (ConcreteCategory.hom (a i)).continuous
        (ConcreteCategory.hom (a j)).continuous) _ (𝟙 T)
    · exact collision hz h
    · intro U p hinf
      have h₁ := hzero p
      rw [hp, atom_inf (p ≫ a i) hinf, smul_zero, zero_add] at h₁ ⊢
      exact ih _ _ h₁
    · intro j hj U p he
      have heq : p ≫ a i = p ≫ a j := ConcreteCategory.hom_ext _ _ he
      have h₁ := hzero p
      rw [hp, heq, merge s z (fun k => p ≫ a k) hj (z i)] at h₁ ⊢
      exact ih _ _ h₁

end CondensedAnalytic.LiquidTheory.Atoms
