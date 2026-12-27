module
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset


variable {n m a b : ℕ}

def moment (d : ℕ) (x : Fin n) (j : Fin d) : ℚ := (x.val : ℚ) ^ j.val

theorem momentWedge (s : Set.powersetCard (Fin n) m) :
    ExteriorAlgebra.ιMulti_family ℚ m (moment m) s ≠ 0 := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  let u : Fin m → ℚ := fun i => ((e i).val : ℚ)
  have inj : Function.Injective u := by
    intro i j h
    apply e.injective
    apply Fin.ext
    exact_mod_cast (show ((e i).val : ℚ) = (e j).val from h)
  intro he
  have h : exteriorPower.ιMulti ℚ m (moment m ∘ e) = 0 := Subtype.ext he
  apply Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have hz := congrArg (exteriorPower.alternatingMapLinearEquiv Matrix.detRowAlternating) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at hz
  exact hz

theorem disjointWedge (s : Set.powersetCard (Fin n) a)
    (t : Set.powersetCard (Fin n) b) (h : Disjoint s.val t.val) :
    ExteriorAlgebra.ιMulti_family ℚ a (moment (a+b)) s *
      ExteriorAlgebra.ιMulti_family ℚ b (moment (a+b)) t ≠ 0 := by
  rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint ℚ _ _ _ h]
  intro he
  apply momentWedge (Set.powersetCard.disjUnion h)
  have h' := congrArg (fun w => (Set.powersetCard.permOfDisjoint h).sign⁻¹ • w) he
  simpa only [inv_smul_smul, smul_zero] using h'

theorem triangularIndependent {E W : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup W] [Module ℚ W]
    (v : Fin m → E) (w : Fin m → E →ₗ[ℚ] W)
    (hd : ∀ i, w i (v i) ≠ 0) (ht : ∀ i j, i < j → w j (v i) = 0) :
    LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hn
  let s := univ.filter fun j => c j ≠ 0
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hn⟩⟩
  let j := s.max' hs
  have hj : c j ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have h := congrArg (w j) hc
  rw [map_sum, map_zero, sum_eq_single j, map_smul] at h
  · exact smul_ne_zero hj (hd j) h
  · intro k _ hkj
    by_cases hz : c k = 0
    · rw [hz, zero_smul, map_zero]
    have hk : k ≤ j := le_max' s k (mem_filter.mpr ⟨mem_univ k, hz⟩)
    rw [map_smul, ht k j (lt_of_le_of_ne hk hkj), smul_zero]
  · simp

/-- Skew set pairs. The ordered cross-intersections give a triangular system. -/
theorem skewBollobas (A B : Fin m → Finset (Fin n))
    (ha : ∀ i, #(A i) = a) (hb : ∀ i, #(B i) = b)
    (hd : ∀ i, Disjoint (A i) (B i)) (ht : ∀ i j, i < j → ¬Disjoint (A i) (B j)) :
    m ≤ (a+b).choose a := by
  let S : Fin m → Set.powersetCard (Fin n) a := fun i => ⟨A i, ha i⟩
  let T : Fin m → Set.powersetCard (Fin n) b := fun i => ⟨B i, hb i⟩
  let U := ⋀[ℚ]^a (Fin (a+b) → ℚ)
  let v := fun i => exteriorPower.ιMulti_family ℚ a (moment (a+b)) (S i)
  let w := fun j => (LinearMap.mulRight ℚ
    (ExteriorAlgebra.ιMulti_family ℚ b (moment (a+b)) (T j))).comp U.subtype
  have li := triangularIndependent v w
    (fun i => disjointWedge (S i) (T i) (hd i))
    (fun i j hij => ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint ℚ _
      (S i) (T j) (ht i j hij))
  simpa only [Fintype.card_fin, exteriorPower.finrank_eq, Module.finrank_pi] using
    li.fintype_card_le_finrank

end BooleanFourierAndSunflowers.Family
