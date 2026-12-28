import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfas
import ErdosHajnalBlockadesAndSixVertexSystems.EhbBBlockade

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Within a forbidden-path class the required scale for an entirely
anticomplete tree grows only exponentially with depth, hence polynomially
with the number of leaves. -/
theorem gyarfas_tree {G : SimpleGraph V} {k q : ℕ}
    (hf : InducedFree (SimpleGraph.pathGraph (k+1)) G) (hq : 0 < q)
    {S : Finset V} (deg : ∀ y ∈ S, (rowIn G y S).card ≤ q) (s : ℕ)
    (hs : (4 + 3*k)^s * q ≤ S.card) : ∃ T ⊆ S, SparseTree G q q s T := by
  classical
  induction s generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hs
    exact tree_leaf_in G q hs
  | succ s ih =>
    let t := (4 + 3*k)^s * q
    have ht : q ≤ t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have hd : ∀ y ∈ S, (rowIn G y S).card < q+1 := fun _ hy => Nat.lt_succ_of_le (deg _ hy)
    have hb : 4*t + k*(q+1+t) ≤ S.card := by
      rw [pow_succ',mul_assoc] at hs
      calc
        _ ≤ 4*t + k*(3*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = (4+3*k)*t := by ring
        _ ≤ S.card := hs
    obtain ⟨A,ha,B,hb',ca,cb,cross⟩ := gyarfas_pair hf (hq.trans_le ht) hd hb
    have step : ∀ C ⊆ S, t ≤ C.card → ∃ T ⊆ C, SparseTree G q q s T := by
      intro C hc hc'
      exact ih (fun y hy => (Finset.card_le_card (rowIn_mono G y hc)).trans (deg y (hc hy))) hc'
    refine tree_combine ha hb' (fullCross_disjoint cross) ?_ (step A ha ca) (step B hb' cb)
    intro y hy
    have h : rowIn G y A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h₁,h₂⟩ := rowIn_spec.mp hx
      exact ((SimpleGraph.compl_adj _ _ _).mp (cross _ h₁ _ hy)).2 h₂.symm
    simpa only [h,Finset.card_empty,mul_zero] using hq

/-- Turning a sparse ordered pair into an anticomplete pair costs nothing
when the relative sparsity threshold is the reciprocal of the width. -/
theorem sparse_to_pure {G : SimpleGraph V} {A B : Finset V}
    (hd : Disjoint A B) (hs : SparseRows G B A A.card) : FullCross Gᶜ A B := by
  intro x hx y hy
  rw [SimpleGraph.compl_adj]
  refine ⟨fun e => Finset.disjoint_left.mp hd hx (e.symm ▸ hy),?_⟩
  intro e
  have hp : 0 < (rowIn G y A).card :=
    Finset.card_pos.mpr ⟨x,rowIn_spec.mpr ⟨hx,e.symm⟩⟩
  exact (hs y hy).not_ge (Nat.le_mul_of_pos_right _ hp)

theorem gyarfas_blockade {G : SimpleGraph V} {k s q : ℕ}
    (hf : InducedFree (SimpleGraph.pathGraph (k+1)) G) (hq : 0 < q)
    {S : Finset V} (deg : ∀ y ∈ S, (rowIn G y S).card ≤ q)
    (hs : (4 + 3*k)^s * q ≤ S.card) :
    ∃ L : List (Finset V), L.length = 2^s ∧
      (∀ A ∈ L, A ⊆ S ∧ A.card = q) ∧ L.Pairwise (FullCross Gᶜ) := by
  obtain ⟨T,ht,hT⟩ := gyarfas_tree hf hq deg s hs
  obtain ⟨L,hl,hL,hp⟩ := tree_blockade hT
  refine ⟨L,hl,fun _ e => ⟨(hL _ e).1.trans ht,(hL _ e).2⟩,?_⟩
  apply hp.imp_of_mem
  intro A B ha _ h
  exact sparse_to_pure h.1 (by rw [(hL A ha).2]; exact h.2)

end Ehb
