module
public import CubicTwistsAndSumOfTwoCubes.CtcGrowth
public import CubicTwistsAndSumOfTwoCubes.CtcPositive
public import CubicTwistsAndSumOfTwoCubes.CtcComposite
public import CubicTwistsAndSumOfTwoCubes.CtcEquivalence
public import CubicTwistsAndSumOfTwoCubes.CtcMatrix
public import CubicTwistsAndSumOfTwoCubes.CtcWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

theorem positive_of_negative (D : StrongBSD) {n : ℕ}
    (hf : CubeFree n) (hn : 3 ≤ n) (hs : sign n = -1) : PositiveSum n :=
  (positive_iff hf (by omega)).mpr (cube_for_negative_sign D hf hs).2.2

theorem composite_minimum {D : StrongBSD} (G : EffectiveGenerators D)
    {n : ℕ} (h : CubeFree n) (hn : 3 ≤ n) (hs : sign n = -1) :
    1 ≤ D.rank n ∧ (∃ P : E n, ¬IsOfFinAddOrder P) ∧
      ∃ x y : ℚ, x^3+y^3=n ∧
        (max (H x) (H y))^2 ≤ 36 * (G.ceiling n)^3 := by
  obtain ⟨hr,_,e⟩ := cube_for_negative_sign D h hs
  exact ⟨hr,(sum_iff_infinite h hn).mp e,negative_minimum G h hs⟩

theorem initial_segment (n : ℕ) (h : 0 < n) (hl : n ≤ 17) (hf : CubeFree n) :
    SumCubes n ↔ n ∈ census := by
  refine ⟨?_,census_verified n⟩
  intro hs
  by_contra hm
  have hn : n ≠ 8 ∧ n ≠ 16 := by
    constructor <;> rintro rfl <;> have h2 := hf.2 2 Nat.prime_two
    · exact (by decide +kernel : ¬ (8:ℕ).factorization 2 < 3) h2
    · exact (by decide +kernel : ¬ (16:ℕ).factorization 2 < 3) h2
  have he : n ∈ ([3,4,5,10,11,14] : List ℕ) := by
    simp only [census,List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain ⟨a,b,c,d,_⟩ := small_exclusions
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a hs
  · exact b hs
  · exact c hs
  · exact ten_fourteen.1 hs
  · exact d hs
  · exact ten_fourteen.2 hs

end CubicTwistsAndSumOfTwoCubes
