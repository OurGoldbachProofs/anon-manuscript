module
public import InterlacingAndEntropy.MatchingPermutations

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching

open Finset Equiv Equiv.Perm
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {S : Finset V} {v u : V} {π : Perm V}

open Polynomial

variable {R : Type} [CommRing R] [DecidableRel G.Adj]

/-- Every coordinate is an unordered edge. False denotes sign +1. -/
def signed (s : G.edgeSet → Bool) : Matrix V V R := Matrix.of fun i j =>
  if h : G.Adj i j then
    if s ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩ then -1 else 1
  else 0

omit [Fintype V] [DecidableEq V] in
theorem signed_edge (s : G.edgeSet → Bool) (h : G.Adj u v) :
    signed (R := R) G s u v =
      if s ⟨s(u,v), (SimpleGraph.mem_edgeSet G).mpr h⟩ then -1 else 1 := by
  simp [signed,h]

theorem diagonal (s : G.edgeSet → Bool) (x : V) :
    (signed (R := R) G s).charmatrix x x = X := by
  simp [Matrix.charmatrix_apply_eq, signed]

theorem edge_product (s : G.edgeSet → Bool) (x y : V) (h : G.Adj x y) :
    (signed (R := R) G s).charmatrix y x * (signed (R := R) G s).charmatrix x y = 1 := by
  have he : (⟨s(y,x), (SimpleGraph.mem_edgeSet G).mpr h.symm⟩ : G.edgeSet) =
      ⟨s(x,y), (SimpleGraph.mem_edgeSet G).mpr h⟩ := Subtype.ext Sym2.eq_swap
  rw [Matrix.charmatrix_apply_ne _ _ _ h.ne.symm, Matrix.charmatrix_apply_ne _ _ _ h.ne,
    signed_edge G s h.symm, signed_edge G s h, he]
  split <;> simp

theorem absent (s : G.edgeSet → Bool) (hn : u ≠ v) (ha : ¬ G.Adj u v) :
    (signed (R := R) G s).charmatrix u v = 0 := by
  rw [Matrix.charmatrix_apply_ne _ _ _ hn]
  simp [signed, ha]

variable {G}

def flipEdge (e : G.edgeSet) (s : G.edgeSet → Bool) : G.edgeSet → Bool :=
  fun x => if x = e then !(s x) else s x

omit [Fintype V] [DecidableRel G.Adj] in
theorem flip_twice (e : G.edgeSet) (s : G.edgeSet → Bool) :
    flipEdge e (flipEdge e s) = s := by
  funext x
  unfold flipEdge
  split <;> simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem flip_ne (e : G.edgeSet) (s : G.edgeSet → Bool) : flipEdge e s ≠ s := by
  intro h
  have hh := congrFun h e
  simp [flipEdge] at hh

theorem flip_same (e : G.edgeSet) (s : G.edgeSet → Bool) (hne : s(u,v) ≠ e.val) :
    (signed (R := R) G (flipEdge e s)).charmatrix u v =
      (signed (R := R) G s).charmatrix u v := by
  by_cases hu : u = v
  · subst v
    rw [diagonal, diagonal]
  by_cases ha : G.Adj u v
  · have hn : (⟨s(u,v),(SimpleGraph.mem_edgeSet G).mpr ha⟩ : G.edgeSet) ≠ e :=
      fun h => hne (congrArg Subtype.val h)
    rw [Matrix.charmatrix_apply_ne _ _ _ hu, Matrix.charmatrix_apply_ne _ _ _ hu,
      signed_edge G _ ha, signed_edge G _ ha]
    simp [flipEdge,hn]
  rw [absent G _ hu ha, absent G _ hu ha]

theorem flip_neg (s : G.edgeSet → Bool) (ha : G.Adj u v) :
    (signed (R := R) G (flipEdge ⟨s(u,v),(SimpleGraph.mem_edgeSet G).mpr ha⟩ s)).charmatrix u v =
      -(signed (R := R) G s).charmatrix u v := by
  rw [Matrix.charmatrix_apply_ne _ _ _ ha.ne, Matrix.charmatrix_apply_ne _ _ _ ha.ne,
    signed_edge G _ ha, signed_edge G _ ha]
  unfold flipEdge
  cases s ⟨s(u,v),(SimpleGraph.mem_edgeSet G).mpr ha⟩ <;> simp

variable (G)

theorem cancel_cycle (ha : G.Adj (π v) v) (hne : π (π v) ≠ v) :
    ∑ s : G.edgeSet → Bool, contribution (signed (R := R) G s).charmatrix univ π = 0 := by
  let e : G.edgeSet := ⟨s(π v,v), (SimpleGraph.mem_edgeSet G).mpr ha⟩
  apply sum_ninvolution (flipEdge e) _ (fun s _ => flip_ne e s)
    (fun _ => mem_univ _) (fun s => flip_twice e s)
  intro s
  have he : ∏ i ∈ (univ.erase v), (signed (R := R) G (flipEdge e s)).charmatrix (π i) i =
      ∏ i ∈ (univ.erase v), (signed (R := R) G s).charmatrix (π i) i := by
    apply prod_congr rfl
    intro i hi
    apply flip_same
    intro h
    rcases Sym2.eq_iff.mp h with h₁|⟨h₁,h₂⟩
    · exact (Finset.mem_erase.mp hi).1 h₁.2
    exact hne (h₂ ▸ h₁)
  rw [contribution, contribution, ← mul_prod_erase _ _ (mem_univ v),
    ← mul_prod_erase _ (fun i => (signed (R := R) G (flipEdge e s)).charmatrix (π i) i)
      (mem_univ v), he, show (signed (R := R) G (flipEdge e s)).charmatrix (π v) v =
      -(signed (R := R) G s).charmatrix (π v) v from flip_neg s ha]
  ring

theorem cancel_other (h : π ∉ pairs G univ) :
    ∑ s : G.edgeSet → Bool, contribution (signed (R := R) G s).charmatrix univ π = 0 := by
  rw [mem_pairs] at h
  push Not at h
  obtain ⟨v,hv,hh⟩ := h
  by_cases ha : G.Adj (π v) v
  · exact cancel_cycle G ha (hh (mem_univ _) ha.symm)
  refine sum_eq_zero fun s _ => ?_
  rw [contribution, ← mul_prod_erase _ _ (mem_univ v), absent G _ hv ha, zero_mul, mul_zero]

/-- Godsil and Gutman identity before division. It holds over every
commutative ring, including rings of positive characteristic. -/
theorem charpoly_sum :
    ∑ s : G.edgeSet → Bool, (signed (R := R) G s).charpoly =
      (2 ^ G.edgeFinset.card : Polynomial R) * poly G univ := by
  have hs (s : G.edgeSet → Bool) : (signed (R := R) G s).charpoly =
      ∑ π : Perm V, contribution (signed (R := R) G s).charmatrix univ π :=
    Matrix.det_apply' _
  simp_rw [hs]
  rw [sum_comm]
  have hsub : pairs G univ ⊆ univ := subset_univ _
  rw [← sum_subset hsub (fun π _ hπ => cancel_other G hπ),sum_comm]
  simp_rw [pair_sum G _ X (diagonal G _) (edge_product G _)]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,G.card_edgeSet]
  simp [poly]

theorem charpoly_mean {K : Type} [Field K] [CharZero K] :
    (Polynomial.C ((2 : K)^G.edgeFinset.card)⁻¹) *
      (∑ s : G.edgeSet → Bool, (signed (R := K) G s).charpoly) = poly G univ := by
  rw [charpoly_sum, ← mul_assoc]
  have hpow : (2 : Polynomial K)^G.edgeFinset.card = C ((2 : K)^G.edgeFinset.card) := by
    rw [map_pow, map_ofNat]
  rw [hpow, ← map_mul, inv_mul_cancel₀ (by simp), map_one, one_mul]

end InterlacingAndEntropy.Matching
