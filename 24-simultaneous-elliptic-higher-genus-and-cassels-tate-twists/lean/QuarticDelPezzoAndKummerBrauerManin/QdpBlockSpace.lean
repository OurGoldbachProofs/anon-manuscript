module
public import QuarticDelPezzoAndKummerBrauerManin.QdpWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G) (t : Slot)

/-- Étale blocks before imposing the norm characters. -/
def blocks : Submodule Bit Word where
  carrier := {a | a t = 0 ∧ (∀ i, ¬ A.Active i → a i = 0) ∧ ∀ g i, a (A.p g i) = a i}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h,k,l⟩ ⟨x,y,z⟩
    exact ⟨by simp [h,x],fun i hi => by simp [k i hi,y i hi],fun g i => by simp [l g i,z g i]⟩
  smul_mem' := by
    rintro c a ⟨h,k,l⟩
    exact ⟨by simp [h],fun i hi => by simp [k i hi],fun g i => by simp [l g i]⟩

def packageRows : blocks A t →ₗ[Bit] (G → Bit) :=
  LinearMap.pi fun g => (normRow A g).comp (blocks A t).subtype

theorem block_mem (a : blocks A t) : a ∈ (packageRows A t).ker ↔ a.val ∈ code A t := by
  constructor
  · intro h
    exact (show Admissible A t a.val from ⟨a.property.1,a.property.2.1,a.property.2.2,
      fun g => congrFun (LinearMap.mem_ker.mp h) g⟩)
  · intro h
    exact LinearMap.mem_ker.mpr (funext (show Admissible A t a.val from h).rows)

theorem code_le_blocks : code A t ≤ blocks A t := by
  intro a (ha : Admissible A t a)
  exact ⟨ha.pivot,ha.off,ha.fixed⟩

theorem flip_product (g h : G) (i : Slot) :
    (flip A (g*h) i : Bit) = (flip A g (A.p h i) : Bit) + (flip A h i : Bit) := by
  rw [← Int.cast_add, parity_eq]
  simp only [flip,A.twist]
  rcases A.unit h i with b | b <;> rcases A.unit g (A.p h i) with c | c <;>
    rw [b,c] <;> decide

theorem norm_product (g h : G) (a : blocks A t) :
    normRow A (g*h) a.val = normRow A g a.val + normRow A h a.val := by
  change (∑ i, (flip A (g*h) i : Bit) * a.val i) =
    (∑ i, (flip A g i : Bit) * a.val i) + (∑ i, (flip A h i : Bit) * a.val i)
  simp only [flip_product,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (A.p h) (fun i => (flip A g i : Bit) * a.val i)]
  simp only [a.property.2.2 h]

theorem norm_identity (a : blocks A t) : normRow A 1 a.val = 0 := by
  have e := norm_product A t 1 1 a
  rw [one_mul] at e
  exact (add_left_cancel (show normRow A 1 a.val + normRow A 1 a.val =
    normRow A 1 a.val + 0 by rw [add_zero];exact e.symm))

end Qdp
