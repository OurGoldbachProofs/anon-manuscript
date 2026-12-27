module

public import StructuralGraphsAndMatroidFlow.WallDensity
public import StructuralGraphsAndMatroidFlow.WallRamsey
public import StructuralGraphsAndMatroidFlow.FlowOrder

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open SimpleGraph
variable {V : Type*}

lemma noTriangles (G : SimpleGraph V) : TriangleFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h S hc
    obtain ⟨_,_,_,u,v,w,-⟩ := is3Clique_iff.mp hc
    exact h u w v
  · intro h x y z a b c
    exact h _ (is3Clique_triple_iff.mpr ⟨a,c,b⟩)

theorem minimumDegreeThreshold [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.CliqueFree 3) (hd : 2 * Fintype.card V < 5 * G.minDegree) :
    G.IsBipartite :=
  andrasfaiErdosSos G ((noTriangles G).mpr h) (fun v =>
    hd.trans_le (Nat.mul_le_mul_left _ (G.minDegree_le_degree v)))

theorem sharpMinimumDegree (t : ℕ) (ht : 1 ≤ t) :
    (pentagon t).CliqueFree 3 ∧ 5 * (pentagon t).minDegree = 2 * Fintype.card (Fin 5 × Fin t) ∧
      ¬ (pentagon t).IsBipartite := by
  let _ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  obtain ⟨a,b,c,d⟩ := pentagonWall t ht
  have h : (pentagon t).IsRegularOfDegree (2*t) := b
  exact ⟨(noTriangles _).mp a,by rw [h.minDegree_eq,c]; ring,d⟩

theorem Ramsey.floorThreshold (k : ℕ) :
    ¬Ramsey.Forces ⌊(2 : ℝ) ^ ((k : ℝ)/2)⌋₊ k ↔ 3 ≤ k := by
  have e : ⌊(2 : ℝ) ^ ((k : ℝ)/2)⌋₊ = Nat.sqrt (2^k) := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt,Real.sqrt_eq_rpow,
      show (k : ℝ)/2 = k * (1/2 : ℝ) by ring,Real.rpow_natCast_mul (by norm_num)]
    norm_cast
  rw [e]
  refine ⟨fun h => ?_,Ramsey.diagonal k⟩
  by_contra! hk
  interval_cases k
  · exact h Ramsey.small.1
  · rw [show Nat.sqrt (2^1) = 1 by norm_num] at h
    exact h Ramsey.small.2.1
  · rw [show Nat.sqrt (2^2) = 2 by norm_num] at h
    exact h Ramsey.small.2.2

theorem Ramsey.lowest :
    Ramsey.Forces 0 0 ∧ ¬Ramsey.Forces 0 1 ∧ ¬Ramsey.Forces 1 2 := by
  refine ⟨fun _ => ⟨∅,rfl,false,?_⟩,?_,?_⟩
  · intro e h
    have := (Finset.mem_powersetCard.mp h).2
    have hu := Finset.card_le_univ e
    rw [Fintype.card_fin] at hu
    omega
  all_goals
    intro h
    obtain ⟨S,hS,-⟩ := h (fun _ => false)
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega

theorem distinctSubsequence {α : Type*} [LinearOrder α] (r s : ℕ)
    (f : Fin (r*s+1) → α) (hf : Function.Injective f) :
    (∃ A : Set (Fin (r*s+1)), A.ncard = r + 1 ∧ StrictMonoOn f A) ∨
    (∃ B : Set (Fin (r*s+1)), B.ncard = s + 1 ∧ StrictAntiOn f B) := by
  rcases monotoneSubsequence r s f with ⟨A,a,h⟩|b
  · exact .inl ⟨A,a,fun _ hi _ hj he => (h hi hj he.le).lt_of_ne (hf.ne he.ne)⟩
  · exact .inr b

end StructuralGraphsAndMatroidFlow
