import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {M N : Type*} [Group M] [Group N] {n : ℕ}

theorem cayForward (f : M →* N) (hi : Function.Injective f)
    {S : Set M} {T : Set N} (sub : ∀ g ∈ S, f g ∈ T)
    (c : HasCycle (SimpleGraph.mulCayley S) n) : HasCycle (SimpleGraph.mulCayley T) n := by
  obtain ⟨hn,x,hx,ha⟩ := cycleCriterion.mp c
  refine cycleCriterion.mpr ⟨hn,_,hi.comp hx,?_⟩
  intro i
  rw [SimpleGraph.mulCayley_adj]
  obtain ⟨ne,h⟩ := (SimpleGraph.mulCayley_adj _ _ _).mp (ha i)
  simp only [Function.comp_apply]
  exact ⟨hi.ne ne,h.imp (fun e => by simpa using sub _ e) (fun e => by simpa using sub _ e)⟩

theorem cayReflect (f : M →* N) (hi : Function.Injective f) (S : Set M)
    (c : HasCycle (SimpleGraph.mulCayley (f '' S)) n) : HasCycle (SimpleGraph.mulCayley S) n := by
  obtain ⟨hn,⟨g⟩⟩ := c
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at g hn ⊢
  let R := {i : Fin (k+3) | ∃ a, f a = (g 0)⁻¹ * g i}
  have allR (i : Fin (k+3)) : i ∈ R := by
    by_contra he
    obtain ⟨p⟩ := SimpleGraph.connected_cycleGraph_add_one.preconnected 0 i
    obtain ⟨d,_,⟨a,ha⟩,hno⟩ := p.exists_boundary_dart R ⟨1,by simp⟩ he
    obtain ⟨_,b,⟨u,hu,rfl⟩,hb⟩ := (SimpleGraph.mulCayley_adj' _ _ _).mp (g.toHom.map_rel' d.adj)
    change g d.toProd.1 * f u = g d.toProd.2 ∨ g d.toProd.1 = g d.toProd.2 * f u at hb
    apply hno
    rcases hb with e | e
    · exact ⟨a*u, by rw [map_mul,ha,mul_assoc,e]⟩
    · exact ⟨a*u⁻¹, by rw [map_mul,map_inv,ha,e,mul_assoc,mul_inv_cancel_right]⟩
  choose x hx using (show ∀ i, ∃ a, f a = (g 0)⁻¹ * g i from allR)
  refine ⟨hn,⟨⟨x,?_⟩,?_⟩⟩
  · intro i j he
    have a := g.toHom.map_rel' he
    rw [SimpleGraph.mulCayley_adj] at a ⊢
    have iff (i j : Fin (k+3)) : (g i)⁻¹ * g j ∈ f '' S → (x i)⁻¹ * x j ∈ S := by
      rintro ⟨z,hz,ez⟩
      have h : z = (x i)⁻¹ * x j := by
        apply hi
        rw [map_mul,map_inv,hx,hx,ez]
        group
      exact h ▸ hz
    exact ⟨fun h => a.1 (mul_left_cancel ((hx i).symm.trans ((congrArg f h).trans (hx j)))),
      a.2.imp (iff i j) (iff j i)⟩
  · intro i j he
    exact g.injective (mul_left_cancel ((hx i).symm.trans ((congrArg f he).trans (hx j))))

variable {α : Type*} [DecidableEq α]

theorem embeddedSwap (ι : Fin n ↪ α) (x y : Fin n) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap x y) = Equiv.swap (ι x) (ι y) := by
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  ext z
  by_cases hz : z ∈ Set.range ι
  · obtain ⟨a,rfl⟩ := hz
    rw [Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.swap_apply_def,apply_ite ι]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hz]
    exact (Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hz ⟨_,rfl⟩)
      (by rintro rfl; exact hz ⟨_,rfl⟩)).symm

def turn (x y z : α) : Equiv.Perm α := Equiv.swap x y * Equiv.swap y z

theorem turnReverse {a b c : α} (h : [a,b,c].Nodup) : (turn a b c)⁻¹ = turn a c b := by
  ext x
  simp only [turn,mul_inv_rev,Equiv.swap_inv,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  simp at h
  split_ifs <;> grind

theorem embeddedTurn (ι : Fin n ↪ α) (x y z : Fin n) :
    Equiv.Perm.viaEmbeddingHom ι (turn x y z) = turn (ι x) (ι y) (ι z) := by
  rw [turn,turn,map_mul,embeddedSwap,embeddedSwap]

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.cayForward
#print axioms ErdosGyarfasPowerOfTwoCycles.cayReflect
#print axioms ErdosGyarfasPowerOfTwoCycles.embeddedSwap
#print axioms ErdosGyarfasPowerOfTwoCycles.turnReverse
#print axioms ErdosGyarfasPowerOfTwoCycles.embeddedTurn
