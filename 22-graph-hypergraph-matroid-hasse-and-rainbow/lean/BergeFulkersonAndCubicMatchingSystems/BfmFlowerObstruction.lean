import BergeFulkersonAndCubicMatchingSystems.BfmFlowerHexagon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! Three selected rows start with different missing rails. Each column
acts by a common rotation after swapping the outer two off-axis rails.
The induced odd permutation cannot close in an odd number of steps. -/

variable {k : Nat}

def missed (d : Edge k → Dir) (i : Col k) : Fin 3 := owner (rails d i)

theorem rotateColumn {D : Fin 6 → Edge k → Dir}
    (hl : ∀ j v, Legal (atVertex (graph k) src (D j) v))
    (hi : ∀ v, Function.Injective (fun j => atVertex (graph k) src (D j) v))
    (i : Col k) : ∃ s, ∀ j, missed (D j) (next i) = rotate s (swap (missed (D j) i)) := by
  have h (j : Fin 6) : Legal (hub (D j) (next i)) := by
    rw [← hubView]
    exact hl _ _
  have h₀ : Function.Injective (fun j => hub (D j) (next i)) := by
    simpa only [hubView] using hi (next i, .b)
  have h₁ (j : Fin 6) : misses (exchange (rails (D j) i)) = 1 :=
    (exchangeMiss _).trans (singleMiss (hl j) i)
  have h₂ (j : Fin 6) := singleMiss (hl j) (next i)
  have h₃ (j : Fin 6) (t : Fin 3) := hl j (next i, leaf t)
  have h₄ (t : Fin 3) := hi (next i, leaf t)
  simp only [sideView] at h₃ h₄
  obtain ⟨s, hs⟩ := rotation _ _ _ h h₀ h₁ h₂ h₃ h₄
  refine ⟨s, fun j => ?_⟩
  unfold missed
  rw [hs j, exchangeOwner _ (singleMiss (hl j) i)]

theorem zeroExists {d : Fin 6 → Dir} (h : Balanced d) : ∃ j, d j = .z := by
  by_contra hn
  have he (j : Fin 6) : (d j == Dir.z) = false := by
    have ht : d j ≠ .z := fun hh => hn ⟨j,hh⟩
    simp [ht]
  have hz := h.1
  simp [Twice, he] at hz

theorem railOwnerExists {D : Fin 6 → Edge k → Dir}
    (hl : ∀ j v, Legal (atVertex (graph k) src (D j) v))
    (he : ∀ e, Balanced (fun j => D j e)) (i : Col k) (a : Fin 3) :
    ∃ j, missed (D j) i = a := by
  have hc : Balanced (fun j => cell (rails (D j) i) a) := by
    fin_cases a
    · exact he (i, .aa)
    · exact he (i, .cd)
    · exact he (i, .dc)
  obtain ⟨j, hj⟩ := zeroExists hc
  exact ⟨j, zeroOwner _ (singleMiss (hl j) i) _ hj⟩

theorem oddRotation : ∀ (s : Bool) (a b c : Fin 3), Triple a b c →
    Triple (rotate s (swap a)) (rotate s (swap b)) (rotate s (swap c)) ∧
    positive (rotate s (swap a)) (rotate s (swap b)) = !(positive a b) := by
  unfold Triple
  decide +kernel

theorem rotationImpossible (a b c : Col k → Fin 3)
    (h₀ : Triple (a 0) (b 0) (c 0))
    (hs : ∀ i, ∃ s, a (next i) = rotate s (swap (a i)) ∧
        b (next i) = rotate s (swap (b i)) ∧ c (next i) = rotate s (swap (c i))) : False := by
  have h (i : Col k) (ht : Triple (a i) (b i) (c i)) :
      Triple (a (next i)) (b (next i)) (c (next i)) ∧
      positive (a (next i)) (b (next i)) = !(positive (a i) (b i)) := by
    obtain ⟨s, ha, hb, hc⟩ := hs i
    rw [ha, hb, hc]
    exact oddRotation _ _ _ _ ht
  have hd := carryAll (fun i => Triple (a i) (b i) (c i)) h₀ (fun i ht => (h i ht).1)
  exact parityFlipImpossible (fun i => positive (a i) (b i)) (fun i => (h i (hd i)).2)

theorem noDisorderedFlower (k : Nat) : ¬ ∃ D : Fin 6 → Edge k → Dir,
    (∀ j v, Legal (atVertex (graph k) src (D j) v)) ∧
    (∀ e, Balanced (fun j => D j e)) ∧
    ∀ v, Function.Injective (fun j => atVertex (graph k) src (D j) v) := by
  rintro ⟨D, hl, he, hi⟩
  obtain ⟨a, ha⟩ := railOwnerExists hl he 0 0
  obtain ⟨b, hb⟩ := railOwnerExists hl he 0 1
  obtain ⟨c, hc⟩ := railOwnerExists hl he 0 2
  refine rotationImpossible (missed (D a)) (missed (D b)) (missed (D c)) ?_ ?_
  · rw [ha, hb, hc]
    unfold Triple
    decide
  · intro i
    obtain ⟨s, hs⟩ := rotateColumn hl hi i
    exact ⟨s, hs a, hs b, hs c⟩

end Bfm.Flower
