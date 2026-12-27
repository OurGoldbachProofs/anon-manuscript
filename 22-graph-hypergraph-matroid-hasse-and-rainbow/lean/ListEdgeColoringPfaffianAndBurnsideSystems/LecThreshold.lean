import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignComplete
import ListEdgeColoringPfaffianAndBurnsideSystems.LecOffline

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Sign
variable {B V E : Type} {d k : ℕ} [Fintype V] [DecidableEq V]
  [Fintype B] [Fintype E] [DecidableEq E] (I : Flags E V d)

def Sharp (k : ℕ) : Prop :=
  (Paintable (adjacent I) (fun _ => k) ↔ d ≤ k) ∧
  (Choosable (adjacent I) (fun _ => k) ↔ d ≤ k) ∧
  ((∃ c : E → Fin k, ∀ x y, adjacent I x y → c x ≠ c y) ↔ d ≤ k)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem port_lower {v : V} (hv : Function.Injective (port I v))
    {c : E → Fin k} (h : ∀ x y, adjacent I x y → c x ≠ c y) : d ≤ k := by
  have hinj : Function.Injective (c ∘ port I v) := by
    intro i j he
    by_contra hn
    exact h _ _ ⟨hv.ne hn,v,i,j,rfl,rfl⟩ he
  simpa using Fintype.card_le_of_injective _ hinj

theorem sharp_unit [Nonempty V] (J : B × Bool ≃ V) (R : Type) [CommRing R]
    (hd : 0 < d) {v : V} (hv : Function.Injective (port I v))
    (h : (pfaffian J R I ^ d).coeff (squarefree E) ≠ 0) (k : ℕ) :
    Sharp I k := by
  have hs : signedCount J I ≠ 0 := by
    intro he
    apply h
    rw [pfaffian_count, he, Int.cast_zero, mul_zero]
  have he : (linePoly I).coeff (profile E d) ≠ 0 := by
    rw [signed_bridge J I hd]
    refine mul_ne_zero ?_ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (Int.cast_ne_zero.mpr hs))
    intro hz
    have eq := unitQ_sq (orientation J I)
    rw [hz] at eq
    norm_num at eq
  have paint (hk : d ≤ k) : Paintable (adjacent I) (fun _ => k) :=
    Poly.schauz_budget he (conflict_vanish _) (fun _ => by rw [profile_apply]; omega)
  refine ⟨⟨?_, paint⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨_, hc⟩ := ha.color
    exact port_lower I hv hc
  · intro ha
    obtain ⟨_, hc⟩ := Choosable.color (@ha)
    exact port_lower I hv hc
  · exact fun hk => (paint hk).choosable
  · exact fun ⟨_,hc⟩ => port_lower I hv hc
  exact fun hk => (paint hk).color

end Sign

end Lec
