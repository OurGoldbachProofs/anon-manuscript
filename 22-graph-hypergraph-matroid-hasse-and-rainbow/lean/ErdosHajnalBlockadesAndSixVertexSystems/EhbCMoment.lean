import ErdosHajnalBlockadesAndSixVertexSystems.EhbCGraph
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCSignature
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {x y n : ℕ}

theorem total_fin (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_castSucc, ih]; rfl

theorem total_permute (e : Equiv.Perm (Fin n)) {f g : ℕ → ℕ}
    (h : ∀ i : Fin n, f i = g (e i)) : total f n = total g n := by
  rw [total_fin, total_fin]
  exact Fintype.sum_equiv e _ _ h

variable (e : SimpleGraph.Iso (graph n x) (graph n y))

theorem iso_link (i j : Fin n) : link x i j = link y (e i) (e j) :=
  Bool.eq_iff_iff.mpr e.map_adj_iff.symm

theorem iso_degCode (i : Fin n) : degCode n x i = degCode n y (e i) := by
  apply total_permute e.toEquiv
  intro j
  rw [iso_link e i j]
  rfl

theorem iso_loadAt (i : Fin n) : loadAt n x i = loadAt n y (e i) := by
  unfold loadAt
  apply total_permute e.toEquiv
  intro j
  have common : total (fun k => (link x i k && link x j k).toNat) n =
      total (fun k => (link y (e i) k && link y (e j) k).toNat) n := by
    apply total_permute e.toEquiv
    intro k
    rw [iso_link e i k, iso_link e j k]
    rfl
  rw [iso_link e i j, iso_degCode e j, common]
  rfl

theorem iso_moment (h : Same (graph n x) (graph n y)) : moment n x = moment n y := by
  obtain ⟨u⟩ := h
  exact total_permute u.toEquiv (fun i => congrArg (· ^ 3) (iso_loadAt u i))

end Ehb
