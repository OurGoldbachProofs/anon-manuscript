import ErdosHajnalBlockadesAndSixVertexSystems.EhbFComb
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {a b v x y : V} {F D : Finset V}

/-- A cross-edge of two exclusive teeth closes a pentagon through the
common centre. -/
theorem teeth_pentagon (hva : G.Adj v a) (hax : G.Adj a x) (hxy : G.Adj x y)
    (hyb : G.Adj y b) (hbv : G.Adj b v) (hvx : Gᶜ.Adj v x) (hvy : Gᶜ.Adj v y)
    (hay : Gᶜ.Adj a y) (hab : Gᶜ.Adj a b) (hxb : Gᶜ.Adj x b) :
    Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) := by
  let f : Fin 5 → V := ![v,a,x,y,b]
  have hi : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hva.ne, hax.ne, hxy.ne, hyb.ne, hbv.ne, hvx.ne, hvy.ne, hay.ne, hab.ne, hxb.ne,
        hva.ne.symm, hax.ne.symm, hxy.ne.symm, hyb.ne.symm, hbv.ne.symm, hvx.ne.symm,
        hvy.ne.symm, hay.ne.symm, hab.ne.symm, hxb.ne.symm]
  refine ⟨⟨⟨f, hi⟩, ?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  fin_cases i <;> fin_cases j <;>
    simp [f, hva, hax, hxy, hyb, hbv, hvx.2, hvy.2, hay.2, hab.2, hxb.2,
      hva.symm, hax.symm, hxy.symm, hyb.symm, hbv.symm,
      hvx.symm.2, hvy.symm.2, hay.symm.2, hab.symm.2, hxb.symm.2] <;> decide

variable [DecidableEq V]

theorem tooth_disjoint (G : SimpleGraph V) (F D : Finset V) :
    (F : Set V).PairwiseDisjoint (tooth G F D) := by
  intro a ha b _ hne
  exact Finset.disjoint_left.mpr fun _ hx hy => (tooth_spec hy).2.2 a ha hne
    (tooth_spec hx).2.1

theorem tooth_anticomplete (hf : InducedFree (SimpleGraph.cycleGraph 5) G)
    (hc : Gᶜ.IsClique F) (hv : ∀ a ∈ F, G.Adj v a) (hd : ∀ b ∈ D, Gᶜ.Adj v b)
    (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b)
    (hx : x ∈ tooth G F D a) (hy : y ∈ tooth G F D b) :
    Gᶜ.Adj x y := by
  obtain ⟨hxd, hax, hnx⟩ := tooth_spec hx
  obtain ⟨hyd, hby, hny⟩ := tooth_spec hy
  have hay : Gᶜ.Adj a y := ⟨fun e => (hd y hyd).2 (e ▸ hv a ha), hny a ha hne⟩
  have hbx : Gᶜ.Adj b x := ⟨fun e => (hd x hxd).2 (e ▸ hv b hb), hnx b hb hne.symm⟩
  exact ⟨fun e => hay.2 (e ▸ hax), fun he => hf (teeth_pentagon (hv _ ha) hax he hby.symm
    (hv _ hb).symm (hd _ hxd) (hd _ hyd) hay (hc ha hb hne) hbx.symm)⟩

theorem tooth_union_bound [Finite V] (hf : InducedFree (SimpleGraph.cycleGraph 5) G)
    (hc : Gᶜ.IsClique F) (hv : ∀ a ∈ F, G.Adj v a) (hd : ∀ b ∈ D, Gᶜ.Adj v b)
    (I : V → Finset V) (his : ∀ a ∈ F, I a ⊆ tooth G F D a)
    (hic : ∀ a ∈ F, Gᶜ.IsClique (I a)) : ∑ a ∈ F, (I a).card ≤ G.indepNum := by
  have hpair : (F : Set V).PairwiseDisjoint I := fun a ha b hb hn =>
    (tooth_disjoint G F D ha hb hn).mono (his a ha) (his b hb)
  have hcl : Gᶜ.IsClique (F.biUnion I) := by
    intro x hx y hy he
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.mp hy
    by_cases hab : a = b
    · subst b
      exact hic _ ha hx hy he
    · exact tooth_anticomplete hf hc hv hd ha hb hab (his _ ha hx) (his _ hb hy)
  rw [← Finset.card_biUnion hpair, ← SimpleGraph.cliqueNum_compl]
  exact hcl.card_le_cliqueNum

end Ehb
