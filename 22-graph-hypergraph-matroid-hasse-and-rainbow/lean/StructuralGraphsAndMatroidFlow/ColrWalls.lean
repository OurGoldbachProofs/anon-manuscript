module

public import StructuralGraphsAndMatroidFlow.ColrBrooks
public import StructuralGraphsAndMatroidFlow.ColrVizing

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem complete_vertex_wall (d : ℕ) :
    (⊤ : SimpleGraph (Fin (d + 1))).maxDegree = d ∧
    (⊤ : SimpleGraph (Fin (d + 1))).chromaticNumber = ↑d + 1 := by
  simp [maxDegree_top, chromaticNumber_top]

lemma walk_parity (c : G.Coloring (Fin 2)) {x y : V} (p : G.Walk x y) :
    p.length % 2 = 0 ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons x z y hx p ih =>
    have h := c.valid hx
    have he : c x = c y ↔ c z ≠ c y := by
      generalize c x = i, c y = j, c z = k at *
      revert h
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    rw [Walk.length_cons, he, Ne, ← ih]
    omega

theorem odd_cycle_wall (k : ℕ) (hk : 1 ≤ k) :
    (cycleGraph (2*k + 1)).maxDegree = 2 ∧
    (cycleGraph (2*k + 1)).chromaticNumber = 3 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.mul_succ]
  let G := cycleGraph (2*l + 3)
  have hr : G.IsRegularOfDegree 2 := fun _ => cycleGraph_degree_three_le
  refine ⟨hr.maxDegree_eq, ?_⟩
  apply (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 2)).mpr
  constructor
  · by_contra h
    have h' := greedy_regular (G := G) connected_cycleGraph_add_one
      (fun x => (hr x).le.trans (by decide : 2 ≤ 3)) (by decide) h
    exact (by decide : 2 ≠ 3) ((hr 0).symm.trans (h' 0))
  rintro ⟨c⟩
  have h := (walk_parity c (cycleGraph.cycle (2*l))).mpr rfl
  rw [cycleGraph.length_cycle] at h
  omega

/-- Each color class in a saturated regular coloring is a fixed-point-free involution. -/
theorem regular_matching_color [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (hr : G.IsRegularOfDegree d) {c : V → V → ℕ} (hc : EdgeColors G d c)
    (i : ℕ) (hi : i < d) :
    ∃ f : V → V, Function.Involutive f ∧ ∀ x, G.Adj x (f x) ∧ c x (f x) = i := by
  have h : ∀ x, ∃ y, G.Adj x y ∧ c x y = i := by
    intro x
    have eq : (G.neighborFinset x).image (c x) = range d := by
      apply eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (hc.2.1 _ _ ((G.mem_neighborFinset ..).mp hy))
      rw [card_range, card_image_iff.mpr, card_neighborFinset_eq_degree, hr x]
      exact fun _ hy _ hz he => hc.2.2 _ _ _ ((G.mem_neighborFinset ..).mp hy)
        ((G.mem_neighborFinset ..).mp hz) he
    obtain ⟨y, hy, hy'⟩ := mem_image.mp (show i ∈ (G.neighborFinset x).image (c x)
      by rw [eq]; exact mem_range.mpr hi)
    exact ⟨y, (G.mem_neighborFinset ..).mp hy, hy'⟩
  choose f hf he using h
  refine ⟨f, ?_, fun x => ⟨hf x, he x⟩⟩
  intro x
  exact hc.2.2 _ _ _ (hf (f x)) (hf x).symm ((he (f x)).trans
    ((he x).symm.trans (hc.1 _ _ (hf x))))

theorem odd_order_regular_class_two [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (hr : G.IsRegularOfDegree d) (hd : 0 < d) (ho : Odd (Fintype.card V)) :
    ¬∃ c, EdgeColors G d c := by
  rintro ⟨c, hc⟩
  obtain ⟨f, hf, hf'⟩ := regular_matching_color hr hc 0 hd
  have hempty : IsEmpty (Function.fixedPoints f) :=
    ⟨fun x => (hf' x).1.ne (Function.mem_fixedPoints_iff.mp x.prop).symm⟩
  have he := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := f) (by
    rw [pow_one, Function.iterate_succ, Function.iterate_one]
    exact funext hf)
  rw [Fintype.card_eq_zero (α := Function.fixedPoints f), Nat.modEq_zero_iff_dvd] at he
  obtain ⟨_, ho⟩ := ho
  omega

theorem odd_complete_wall (k : ℕ) (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin (2*k+1))).maxDegree = 2*k ∧
    (∃ c, EdgeColors (⊤ : SimpleGraph (Fin (2*k+1))) (2*k+1) c) ∧
    ¬∃ c, EdgeColors (⊤ : SimpleGraph (Fin (2*k+1))) (2*k) c := by
  have he := (complete_vertex_wall (2*k)).1
  have hu := vizing (⊤ : SimpleGraph (Fin (2*k+1)))
  rw [he] at hu
  refine ⟨he, hu, ?_⟩
  apply odd_order_regular_class_two _ (by omega) (by rw [Fintype.card_fin]; exact ⟨k, rfl⟩)
  intro v
  simp [degree, neighborFinset_top, card_compl]

end StructuralGraphsAndMatroidFlow
