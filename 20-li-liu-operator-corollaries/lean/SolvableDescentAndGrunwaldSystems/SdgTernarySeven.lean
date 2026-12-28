import SolvableDescentAndGrunwaldSystems.SdgPlaneEncoding
import SolvableDescentAndGrunwaldSystems.SdgAvoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

attribute [local irreducible] canonicalPlanes

def fromPlanes (v : Fin 7 → ↥canonicalPlanes) : Fin 6 → Fin 6 → Fin 6 → ZMod 3 :=
  adjacent (fun i j k => decodeBit (((v i).val j).val k))

theorem cover_avoiding (g : Fin 6 → Fin 6 → Fin 6 → ZMod 3)
    (h : ¬ forcesAll g) : g ∈ Set.range fromPlanes := by
  rw [forcing_iff,not_not] at h
  obtain ⟨f,rfl⟩ := h
  let p := fun i j k => (f i j k).val
  refine ⟨fun i => ⟨planeBits (p i),planeBits_mem (p i)⟩,?_⟩
  unfold fromPlanes
  refine Eq.trans ?_ (normalized_difference p)
  apply congrArg adjacent
  funext i j k
  exact decode_plane (p i) (fun j k => (f i j k).property) j k

theorem seven_suffices :
    ∃ g : Fin 6 → Fin 6 → Fin 6 → ZMod 3, forcesAll g := by
  by_contra! h
  have hs : Function.Surjective fromPlanes := fun g => cover_avoiding g (h g)
  have he := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card] at he
  have hb : (127^7 - 2*63^7 + 32^7)^7 < (((3:ℕ)^6)^6)^6 := by decide +kernel
  exact hb.not_ge (he.trans (Nat.pow_le_pow_left plane_bound _))

end SolvableDescentAndGrunwaldSystems
