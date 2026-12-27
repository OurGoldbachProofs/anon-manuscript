import BergeFulkersonAndCubicMatchingSystems.BfmFlowerOrientation
import BergeFulkersonAndCubicMatchingSystems.BfmMazCovers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! Every Petersen double cover uses each perfect matching exactly once.
We recover the index of each matching even if the input rows are not
assumed distinct. -/

theorem petersenMass (y : Fin 6 → Nat) (h : ∀ e, Maz.project y e = 2) :
    ∀ i, y i = 1 := by
  have h01 : y 0 + y 1 = 2 := h 0
  have h02 : y 0 + y 2 = 2 := h 6
  have h12 : y 1 + y 2 = 2 := h 3
  have h03 : y 0 + y 3 = 2 := h 5
  have h04 : y 0 + y 4 = 2 := h 2
  have h05 : y 0 + y 5 = 2 := h 14
  have a : y 0 = 1 := by omega
  have b : y 1 = 1 := by omega
  have c : y 2 = 1 := by omega
  have d : y 3 = 1 := by omega
  have e : y 4 = 1 := by omega
  have f : y 5 = 1 := by omega
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

def labelCounts (l : Fin 6 → Fin 6) (i : Fin 6) : Nat :=
  Maz.basis (l 0) i + Maz.basis (l 1) i + Maz.basis (l 2) i +
  Maz.basis (l 3) i + Maz.basis (l 4) i + Maz.basis (l 5) i

theorem aggregate (l : Fin 6 → Fin 6) :
    Maz.project (labelCounts l) = Maz.six (fun j => Maz.pTable (l j)) := by
  unfold labelCounts
  rw [Maz.project_add, Maz.project_add, Maz.project_add, Maz.project_add, Maz.project_add]
  rfl

theorem petersenRows {m : Fin 6 → Fin 15 → Nat}
    (hm : ∀ j, Maz.PM Maz.petersen (m j)) (ht : ∀ e, Maz.six m e = 2) :
    ∃ r : Fin 6 → Fin 6, Function.Injective r ∧ ∀ i, m (r i) = Maz.pTable i := by
  obtain ⟨l, hl⟩ := Classical.axiomOfChoice (fun j => Maz.petersen_classify (hm j))
  have eq : m = (fun j => Maz.pTable (l j)) := funext hl
  have h : ∀ i, labelCounts l i = 1 := by
    apply petersenMass
    rw [aggregate, ← eq]
    exact ht
  have hs : ∀ i, ∃ j, l j = i := by
    intro i
    by_contra hn
    have neq (j : Fin 6) : l j ≠ i := fun he => hn ⟨j, he⟩
    have hi := h i
    simp [labelCounts, Maz.basis, neq] at hi
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice hs
  refine ⟨r, fun i j hij => ?_, fun i => ?_⟩
  · exact (hr i).symm.trans ((congrArg l hij).trans (hr j))
  · rw [hl, hr]

def omitted (d : Fin 15 → Dir) (e : Fin 15) : Nat := (d e == Dir.z).toNat

theorem omittedPM {d : Fin 15 → Dir} (h : ∀ v, Legal (atVertex Maz.ps Maz.pl d v)) :
    Maz.PM Maz.petersen (omitted d) := by
  intro v
  have hh := (h v).1
  simp only [One, atVertex, outwardZero] at hh
  exact hh

theorem directedRows (D : Fin 6 → Fin 15 → Dir)
    (hv : ∀ j v, Legal (atVertex Maz.ps Maz.pl (D j) v))
    (he : ∀ e, Balanced (fun j => D j e)) :
    ∃ r : Fin 6 → Fin 6, Function.Injective r ∧ ∀ i, omitted (D (r i)) = Maz.pTable i :=
  petersenRows (m := fun j => omitted (D j)) (fun j => omittedPM (hv j)) (fun e => (he e).1)

theorem zeroOfOmitted {d : Fin 15 → Dir} {i : Fin 6} (h : omitted d = Maz.pTable i)
    (e : Fin 15) (he : Maz.pTable i e = 1) : d e = .z := by
  have h₁ : (d e == Dir.z).toNat = 1 := (congrFun h e).trans he
  cases hx : d e
  · rfl
  · rw [hx] at h₁
    contradiction
  · rw [hx] at h₁
    contradiction

end Bfm.Flower
