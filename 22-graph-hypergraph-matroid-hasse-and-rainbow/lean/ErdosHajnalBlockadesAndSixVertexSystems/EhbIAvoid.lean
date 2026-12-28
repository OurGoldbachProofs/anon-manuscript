import ErdosHajnalBlockadesAndSixVertexSystems.EhbIPaley
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCPairs
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAAmplify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

local instance adj17 (x : ℕ) : DecidableRel (graph 6 x).Adj :=
  fun i j => inferInstanceAs (Decidable (link x i.val j.val = true))

theorem absent3440 : InducedFree (graph 6 3440) paley17 := by
  rintro ⟨e⟩
  obtain ⟨f,h⟩ := normalize17 0 e
  have hit (i j : Fin 6) (p : (graph 6 3440).Adj i j) : paley17.Adj (f i) (f j) :=
    f.map_rel_iff.mpr p
  have miss (i j : Fin 6) (p : (graph 6 3440)ᶜ.Adj i j) : paley17ᶜ.Adj (f i) (f j) :=
    (SimpleGraph.Embedding.complEquiv f).map_rel_iff.mpr p
  have b : ∀ x1 : Fin 17, paley17ᶜ.Adj 0 x1 →
      ∀ x2 : Fin 17, paley17ᶜ.Adj 0 x2 → paley17ᶜ.Adj x1 x2 →
      ∀ x3 : Fin 17, paley17ᶜ.Adj 0 x3 → paley17.Adj x1 x3 → paley17.Adj x2 x3 →
      ∀ x4 : Fin 17, paley17.Adj 0 x4 → paley17ᶜ.Adj x1 x4 → paley17.Adj x2 x4 → paley17ᶜ.Adj x3 x4 →
      ∀ x5 : Fin 17, paley17.Adj 0 x5 → paley17.Adj x1 x5 → paley17ᶜ.Adj x2 x5 → paley17ᶜ.Adj x3 x5 → paley17ᶜ.Adj x4 x5 → False := by
    decide +kernel
  rw [← h] at b
  exact b
    _ (miss 0 1 (by decide))
    _ (miss 0 2 (by decide)) (miss 1 2 (by decide))
    _ (miss 0 3 (by decide)) (hit 1 3 (by decide)) (hit 2 3 (by decide))
    _ (hit 0 4 (by decide)) (miss 1 4 (by decide)) (hit 2 4 (by decide)) (miss 3 4 (by decide))
    _ (hit 0 5 (by decide)) (hit 1 5 (by decide)) (miss 2 5 (by decide)) (miss 3 5 (by decide)) (miss 4 5 (by decide))

theorem absent1465 : InducedFree (graph 6 1465) paley17 := by
  rintro ⟨e⟩
  obtain ⟨f,h⟩ := normalize17 0 e
  have hit (i j : Fin 6) (p : (graph 6 1465).Adj i j) : paley17.Adj (f i) (f j) :=
    f.map_rel_iff.mpr p
  have miss (i j : Fin 6) (p : (graph 6 1465)ᶜ.Adj i j) : paley17ᶜ.Adj (f i) (f j) :=
    (SimpleGraph.Embedding.complEquiv f).map_rel_iff.mpr p
  have b : ∀ x1 : Fin 17, paley17.Adj 0 x1 →
      ∀ x2 : Fin 17, paley17ᶜ.Adj 0 x2 → paley17ᶜ.Adj x1 x2 →
      ∀ x3 : Fin 17, paley17.Adj 0 x3 → paley17.Adj x1 x3 → paley17.Adj x2 x3 →
      ∀ x4 : Fin 17, paley17ᶜ.Adj 0 x4 → paley17.Adj x1 x4 → paley17.Adj x2 x4 → paley17ᶜ.Adj x3 x4 →
      ∀ x5 : Fin 17, paley17.Adj 0 x5 → paley17ᶜ.Adj x1 x5 → paley17ᶜ.Adj x2 x5 → paley17ᶜ.Adj x3 x5 → paley17ᶜ.Adj x4 x5 → False := by
    decide +kernel
  rw [← h] at b
  exact b
    _ (hit 0 1 (by decide))
    _ (miss 0 2 (by decide)) (miss 1 2 (by decide))
    _ (hit 0 3 (by decide)) (hit 1 3 (by decide)) (hit 2 3 (by decide))
    _ (miss 0 4 (by decide)) (hit 1 4 (by decide)) (hit 2 4 (by decide)) (miss 3 4 (by decide))
    _ (hit 0 5 (by decide)) (miss 1 5 (by decide)) (miss 2 5 (by decide)) (miss 3 5 (by decide)) (miss 4 5 (by decide))

end Ehb
