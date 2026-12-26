import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Dimension bounds for the independent cyclic shifts of an edge allocation. -/

namespace GraphMatroidUltimate

open Finset Module

noncomputable section

variable {k : ℕ} (F : Type*) [Field F]

abbrev LatinEdges (k : ℕ) := Finset (Fin k × Fin k)
abbrev LatinPotentials (F : Type*) (k : ℕ) := (Fin k ⊕ Fin k) → F

/-- Row and column rotations act on an edge by their difference. -/
def latinDelta (E : LatinEdges k) :
    LatinPotentials F k →ₗ[F] (E → F) where
  toFun x e := x (.inl e.val.1) - x (.inr e.val.2)
  map_add' x y := by funext e; simp [add_sub_add_comm]
  map_smul' c x := by funext e; simp [mul_sub]

def latinRank (E : LatinEdges k) : ℕ := finrank F (latinDelta F E).range

/-- Adding all missing edge observations, and anchoring one row, recovers
every vertex potential whenever the enlarged graph has trivial anchored kernel. -/
theorem latinRank_bound (E H : LatinEdges k) (hEH : E ⊆ H) (a : Fin k)
    (connected : ∀ x : LatinPotentials F k, x (.inl a) = 0 →
      (∀ i j, (i,j) ∈ H → x (.inl i) = x (.inr j)) → x = 0) :
    2 * k ≤ latinRank F E + (H.card - E.card) + 1 := by
  let g : LatinPotentials F k →ₗ[F] F := LinearMap.proj (.inl a)
  let f := ((latinDelta F E).rangeRestrict.prod (latinDelta F (H \ E))).prod g
  have hk (x : LatinPotentials F k) (hx : f x = 0) : x = 0 := by
    refine connected x (congrArg Prod.snd hx) ?_
    intro i j hij
    apply sub_eq_zero.mp
    by_cases h : (i,j) ∈ E
    · have hh := congrArg (fun y => (y.1.1.val ⟨(i,j),h⟩)) hx
      exact hh
    · have hh := congrArg (fun y => y.1.2 ⟨(i,j), mem_sdiff.mpr ⟨hij,h⟩⟩) hx
      exact hh
  have hi : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (hk _ (by rw [map_sub, h, sub_self]))
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [LatinPotentials, finrank_prod, finrank_pi, Fintype.card_sum, Fintype.card_fin,
    finrank_self, Fintype.card_coe, card_sdiff_of_subset hEH, latinRank, two_mul] using hdim

theorem latinRank_all (E : LatinEdges k) (hk : 0 < k) :
    2 * k ≤ latinRank F E + (k ^ 2 - E.card) + 1 := by
  let a : Fin k := ⟨0,hk⟩
  have hc : (univ : LatinEdges k).card = k ^ 2 := by simp [sq]
  rw [← hc]
  apply latinRank_bound F E univ (subset_univ _) a
  intro x ha hx
  funext v
  cases v with
  | inl i => exact (hx i a (mem_univ _)).trans ((hx a a (mem_univ _)).symm.trans ha)
  | inr j => exact (hx a j (mem_univ _)).symm.trans ha

theorem latinCorner_bound (E : LatinEdges k) {j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    2 * k ≤ j + latinRank F E + k ^ 2 - E.card := by
  have := latinRank_all F E hk
  have hh : E.card ≤ k ^ 2 := by simpa [sq] using card_le_univ E
  omega

/-- The deleted edges of a complete factor. -/
def latinMatching (π : Equiv.Perm (Fin k)) : LatinEdges k :=
  univ.image (fun i => (i,π i))

theorem latinMatching_size (π : Equiv.Perm (Fin k)) :
    (latinMatching π).card = k := by
  rw [latinMatching, card_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h)]
  simp

theorem latinChoice (hk : 3 ≤ k) (a b : Fin k) :
    ∃ j : Fin k, j ≠ a ∧ j ≠ b := by
  have h : ({a,b} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_le_two hk
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card h
  simpa using (show ∃ j : Fin k, j ∉ ({a,b} : Finset (Fin k)) from ⟨j,hj⟩)

theorem latinRank_deleted (E : LatinEdges k) (hk : 3 ≤ k)
    (π : Equiv.Perm (Fin k)) (hE : Disjoint E (latinMatching π)) :
    2 * k ≤ latinRank F E + (k ^ 2 - k - E.card) + 1 := by
  let a : Fin k := ⟨0,by omega⟩
  let H : LatinEdges k := univ \ latinMatching π
  have hc : H.card = k ^ 2 - k := by
    rw [show H = _ from rfl, card_sdiff_of_subset (subset_univ _), latinMatching_size]
    simp [sq]
  have hs : E ⊆ H := fun _ he =>
    mem_sdiff.mpr ⟨mem_univ _, fun hp => disjoint_left.mp hE he hp⟩
  have hgood (i j : Fin k) (h : j ≠ π i) : (i,j) ∈ H := by
    simp [H, latinMatching, Ne.symm h]
  rw [← hc]
  apply latinRank_bound F E H hs a
  intro x ha hx
  have hr (i : Fin k) : x (.inl i) = 0 := by
    obtain ⟨j, hji, hja⟩ := latinChoice hk (π i) (π a)
    exact (hx i j (hgood i j hji)).trans ((hx a j (hgood a j hja)).symm.trans ha)
  funext v
  cases v with
  | inl i => exact hr i
  | inr j =>
    obtain ⟨l, hlj, _⟩ := latinChoice hk j j
    obtain ⟨i, rfl⟩ := π.surjective l
    exact (hx i j (hgood i j (Ne.symm hlj))).symm.trans (hr i)

/-- Here E consists of the split edges, its complement has size f₀, and
a positive number b of complete factors gives a matching avoiding E. -/
theorem latinFree_bound (E : LatinEdges k) {b f₀ : ℕ} (hk : 3 ≤ k) (hb : b ≤ k)
    (hf : f₀ + E.card = k ^ 2)
    (hfull : 0 < b → ∃ π : Equiv.Perm (Fin k), Disjoint E (latinMatching π)) :
    3 * k - 1 ≤ f₀ + k - b + latinRank F E := by
  by_cases hz : b = 0
  · have := latinRank_all F E (by omega)
    omega
  · obtain ⟨π,hπ⟩ := hfull (by omega)
    have := latinRank_deleted F E hk π hπ
    have hsize := card_le_card (show E ⊆ univ \ latinMatching π from fun _ he =>
      mem_sdiff.mpr ⟨mem_univ _, fun hp => disjoint_left.mp hπ he hp⟩)
    rw [card_sdiff_of_subset (subset_univ _), latinMatching_size] at hsize
    have hu : (univ : LatinEdges k).card = k ^ 2 := by simp [sq]
    rw [hu] at hsize
    have hk2 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

end

end GraphMatroidUltimate
