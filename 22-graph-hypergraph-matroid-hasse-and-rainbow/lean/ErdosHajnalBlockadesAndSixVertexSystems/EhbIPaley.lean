import ErdosHajnalBlockadesAndSixVertexSystems.EhbCGraph
import ErdosHajnalBlockadesAndSixVertexSystems.EhbARamsey
import Mathlib.Algebra.Ring.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- The nonzero squares modulo seventeen. -/
def residue17 (x : Fin 17) : Bool := bitAt 107286 x.val

theorem squares17 : ∀ x, residue17 x = true ↔ x ≠ 0 ∧ ∃ t : Fin 17, t*t = x := by
  decide +kernel

def paley17 : SimpleGraph (Fin 17) where
  Adj i j := residue17 (i - j)
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance paley_dec : DecidableRel paley17.Adj :=
  fun i j => inferInstanceAs (Decidable (residue17 (i-j) = true))

def shift17 (a : Fin 17) : SimpleGraph.Embedding paley17 paley17 where
  toFun i := i - a
  inj' := fun _ _ h => sub_left_injective h
  map_rel_iff' := by
    intro i j
    change residue17 (i - a - (j - a)) = true ↔ residue17 (i-j) = true
    rw [sub_sub_sub_cancel_right]

def flip17 : SimpleGraph.Embedding paley17ᶜ paley17 where
  toFun i := 3*i
  inj' := by
    unfold Function.Injective
    decide +kernel
  map_rel_iff' := by
    change ∀ {i j : Fin 17}, paley17.Adj (3*i) (3*j) ↔ paley17ᶜ.Adj i j
    decide +kernel

theorem normalize17 {n : ℕ} {H : SimpleGraph (Fin n)} (x : Fin n)
    (e : SimpleGraph.Embedding H paley17) :
    ∃ f : SimpleGraph.Embedding H paley17, f x = 0 :=
  ⟨e.trans (shift17 (e x)), sub_self (e x)⟩

theorem no_four17 : paley17.CliqueFree 4 := by
  rw [clique_free_iff_induced]
  rintro ⟨e⟩
  obtain ⟨f, h⟩ := normalize17 0 e
  have k (i j : Fin 4) (ne : i ≠ j) : paley17.Adj (f i) (f j) :=
    f.map_rel_iff.mpr ne
  have b : ∀ i : Fin 17, paley17.Adj 0 i →
      ∀ j, paley17.Adj 0 j → paley17.Adj i j →
      ∀ l, paley17.Adj 0 l → paley17.Adj i l → ¬paley17.Adj j l := by
    decide +kernel
  rw [← h] at b
  exact b _ (k 0 1 (by decide)) _ (k 0 2 (by decide)) (k 1 2 (by decide))
    _ (k 0 3 (by decide)) (k 1 3 (by decide)) (k 2 3 (by decide))

theorem size17 : homNum paley17 = 3 := by
  have low : 3 ≤ paley17.cliqueNum := by
    have t : paley17.IsClique (↑({0,1,2} : Finset (Fin 17)) : Set (Fin 17)) := by
      change ∀ ⦃i : Fin 17⦄, i ∈ ({0,1,2} : Finset (Fin 17)) →
        ∀ ⦃j : Fin 17⦄, j ∈ ({0,1,2} : Finset (Fin 17)) → i ≠ j → paley17.Adj i j
      decide +kernel
    exact t.card_le_cliqueNum
  have b := clique_free_iff_lt.mp no_four17
  have a : paley17ᶜ.cliqueNum < 4 :=
    clique_free_iff_lt.mp (clique_free_iff_induced.mpr
      (inducedFree_restrict (clique_free_iff_induced.mp no_four17) flip17))
  rw [SimpleGraph.cliqueNum_compl] at a
  rw [homNum_eq]
  omega

end Ehb
