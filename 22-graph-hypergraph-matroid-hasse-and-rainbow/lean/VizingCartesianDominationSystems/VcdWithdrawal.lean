import VizingCartesianDominationSystems.VcdMultipartite
import VizingCartesianDominationSystems.VcdTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def oldExpression (a b x y : ℤ) := 3*a*b-2*a*y-2*x*b+x*y

theorem excess_term (a b x y : ℤ) :
    oldExpression a b x y = a*b-x*y + 2*(a-x)*(b-y) := by
  unfold oldExpression
  ring

theorem unit_gamma {V : Type*} [Fintype V] [Unique V] (G : SimpleGraph V) :
    gamma G = 1 := by
  have h : gamma G ≤ 1 := by
    simpa [gamma,Fintype.card_unique] using cost_card G Finset.univ
  exact le_antisymm h (gamma_pos G)

theorem withdrawn_failure :
    let K := (⊤ : SimpleGraph Unit)
    let a := (gamma K : ℤ)
    let x := a - rho K
    gamma (K.boxProd K) = 1 ∧ oldExpression a a x x = 3 ∧
      ¬ oldExpression a a x x ≤ (gamma (K.boxProd K) : ℤ) := by
  dsimp only
  let _ : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim _ _⟩
  have h : rho (⊤ : SimpleGraph Unit) = gamma (⊤ : SimpleGraph Unit) :=
    edgeless_pack (fun x y => by cases x; cases y; simp)
  rw [h,unit_gamma,unit_gamma]
  norm_num [oldExpression]

theorem decimal_gap :
    let a : ℤ := 100000
    let x : ℤ := 74267
    10000 * oldExpression a a x x < 5809 * a * a ∧
      10000 * (a+x) * a < 3 * 5809 * a * a := by
  decide

theorem path_five_failure :
    let G := (⊤ : SimpleGraph Unit)
    let H := SimpleGraph.pathGraph 5
    let P : Finset (Fin 5) := {0,4}
    Pack H P ∧ cost H (missed H P) = 1 ∧ gamma (G.boxProd H) = 2 ∧
    3 * gamma (G.boxProd H) < 3 * P.card * gamma G +
      cost H (missed H P) * (2 * gamma G - rho G) := by
  let G := (⊤ : SimpleGraph Unit)
  let H := SimpleGraph.pathGraph 5
  let P : Finset (Fin 5) := {0,4}
  have hp : Pack H P := by
    have he : ∀ x a b : Fin 5, a ∈ P → Near H x a → b ∈ P → Near H x b → a = b := by
      unfold Near
      decide
    intro x
    exact Finset.card_le_one.mpr fun a ha b hb =>
      he x a b (selected.mp ha).1 (selected.mp ha).2 (selected.mp hb).1 (selected.mp hb).2
  have hm : missed H P = {2} := by
    apply Finset.ext
    simp_rw [in_missed,Hits,Near]
    decide
  have hs : cost H (missed H P) = 1 := by
    rw [hm]
    obtain ⟨D,he,hD⟩ := optimal H {2}
    obtain ⟨x,hx,_⟩ := hD 2 (Finset.mem_singleton_self _)
    have h := cost_card H {2}
    rw [Finset.card_singleton] at h
    have := Finset.card_pos.mpr (show D.Nonempty from ⟨_,hx⟩)
    omega
  have ht : P.card = 2 := by decide
  have hd : gamma (G.boxProd H) = 2 := by
    have h := packing_bound G H
    have hh := pack_le H hp
    rw [unit_gamma,mul_one] at h
    have hb : Dominates (G.boxProd H) {((),1),((),3)} := by
      rintro ⟨⟨⟩,y⟩
      have he : ∀ z, Near H z 1 ∨ Near H z 3 := by unfold Near; decide
      rcases he y with a|a
      · exact ⟨((),1),by simp,(product_near _ _).mpr (Or.inr ⟨a,rfl⟩)⟩
      · exact ⟨((),3),by simp,(product_near _ _).mpr (Or.inr ⟨a,rfl⟩)⟩
    exact le_antisymm ((gamma_le _ hb).trans (by decide)) (by omega)
  refine ⟨hp,hs,hd,?_⟩
  change 3 * gamma (G.boxProd H) < 3 * P.card * gamma G + cost H (missed H P) * (2 * gamma G - rho G)
  have he := rho_le G
  rw [unit_gamma] at he
  rw [hd,ht,hs,unit_gamma]
  omega

end VizingCartesianDominationSystems
