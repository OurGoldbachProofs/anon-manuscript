import ErdosHajnalBlockadesAndSixVertexSystems.EhbCUnique
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCPrimeList
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Unordered pairs stored with their smaller code first. -/
def duals : List (ℕ × ℕ) :=
  [(1187, 3959), (1191, 3447), (1196, 7917), (1197, 3887), (1198, 3453), (1199, 1271), (1260,
    3958), (1261, 1469), (1270, 3449), (1465, 3443), (3440, 7916), (3441, 3452), (3448, 3885)]

theorem duals_verified : ∀ p ∈ duals, Dual p.1 p.2 := by
  intro p h
  simp only [duals, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dual_sound (p := 66333) (by decide +kernel)
  · exact dual_sound (p := 5475) (by decide +kernel)
  · exact dual_sound (p := 6490) (by decide +kernel)
  · exact dual_sound (p := 8940) (by decide +kernel)
  · exact dual_sound (p := 34644) (by decide +kernel)
  · exact dual_sound (p := 34077) (by decide +kernel)
  · exact dual_sound (p := 79941) (by decide +kernel)
  · exact dual_sound (p := 46117) (by decide +kernel)
  · exact dual_sound (p := 5986) (by decide +kernel)
  · exact dual_sound (p := 6819) (by decide +kernel)
  · exact dual_sound (p := 43800) (by decide +kernel)
  · exact dual_sound (p := 103468) (by decide +kernel)
  · exact dual_sound (p := 6868) (by decide +kernel)

def ends : List ℕ := duals.flatMap (fun p => [p.1, p.2])

theorem dual_partition :
    duals.length = 13 ∧ duals.Nodup ∧ ends.Nodup ∧
    (∀ p ∈ duals, p.1 < p.2) ∧
    (∀ x ∈ ends, x ∈ prime6) ∧ (∀ x ∈ prime6, x ∈ ends) := by
  decide +kernel

theorem end_mem {x : ℕ} : x ∈ ends ↔ x ∈ table6 ∧ IsPrime (graph 6 x) := by
  rw [← prime_representative]
  exact ⟨dual_partition.2.2.2.2.1 _, dual_partition.2.2.2.2.2 _⟩

theorem prime_classes (G : SimpleGraph (Fin 6)) :
    IsPrime G ↔ ∃ p ∈ duals, Same (graph 6 p.1) G ∨ Same (graph 6 p.2) G := by
  constructor
  · intro h
    obtain ⟨x, a, ⟨e⟩⟩ := cover6 G
    have hx := end_mem.mpr ⟨a, (prime_iso e).mpr h⟩
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    refine ⟨p, hp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact .inl ⟨e⟩
    · exact .inr ⟨e⟩
  · rintro ⟨p, hp, h⟩
    have hpair (x : ℕ) (hm : x ∈ [p.1, p.2]) (g : Same (graph 6 x) G) : IsPrime G := by
      obtain ⟨e⟩ := g
      exact (prime_iso e).mp (end_mem.mp (List.mem_flatMap.mpr ⟨p, hp, hm⟩)).2
    exact h.elim (hpair _ (by simp)) (hpair _ (by simp))

theorem unique_dual {x y z : ℕ} (hy : y ∈ table6) (hz : z ∈ table6)
    (e : Dual x y) (f : Dual x z) : y = z := by
  obtain ⟨u⟩ := e
  obtain ⟨v⟩ := f
  exact only_once hy hz ⟨u.symm.trans v⟩

end Ehb
