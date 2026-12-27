import BergeFulkersonAndCubicMatchingSystems.BfmFlowerFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

variable {V E : Type}

def Proper3 (s : V → Star E) : Prop :=
  ∃ c : E → Fin 3, ∀ v, Triple (c (s v).1) (c (s v).2.1) (c (s v).2.2)

theorem coverProper {s : V → Star E} (h : Cover 3 s) : Proper3 s := by
  obtain ⟨M,hm,he⟩ := h
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice he
  refine ⟨c, fun v => ?_⟩
  have hs (i : Fin 3) := hm i v
  unfold One at hs
  have a := hs (c (s v).1)
  have b := hs (c (s v).2.1)
  rw [hc] at a b
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [ht, hc] at a
    change 2 + _ = 1 at a
    omega
  · rw [ht, hc] at a
    change 1 + _ + 1 = 1 at a
    omega
  · rw [ht, hc] at b
    change _ + 1 + 1 = 1 at b
    omega

theorem triangleColours : ∀ a b c x y w, Triple a w y → Triple b x w → Triple c y x →
    Triple a b c := by
  unfold Triple
  decide +kernel

theorem collapse (G : Maz.Graph V E) (h : Proper3 (star G)) : Proper3 G.star := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e => c (.inl e), fun v => ?_⟩
  exact triangleColours _ _ _ (c (.inr (v,0))) (c (.inr (v,1))) (c (.inr (v,2)))
    (hc (v,0)) (hc (v,1)) (hc (v,2))

theorem colourRows : ∀ a b c : Fin 3, Triple a b c → ∀ i : Fin 3,
    (a == i).toNat + (b == i).toNat + (c == i).toNat = 1 := by
  unfold Triple
  decide +kernel

theorem noThreePetersen : ¬ Proper3 Maz.ps := by
  rintro ⟨c,hc⟩
  let m := fun i e => (c e == i).toNat
  have hm (i : Fin 3) : Maz.PM Maz.petersen (m i) :=
    fun v => colourRows _ _ _ (hc v) i
  have hh : ∀ a : Fin 3, 1 ≤
      (a == 0).toNat + (a == 1).toNat + (a == 2).toNat + (a == 0).toNat := by decide
  refine Maz.petersen_no_four ⟨![m 0,m 1,m 2,m 0], ?_, fun e => hh _⟩
  intro i
  fin_cases i
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 0

end Tri

theorem flowerIndex (k : Nat) : Cover 4 (graph k) ∧ ¬ Cover 3 (graph k) :=
  ⟨flowerFour k, fun h => flowerNotTait k (Tri.coverProper h)⟩

theorem expandedIndex (k : Nat) :
    Cover 4 (expanded k).star ∧ ¬ Cover 3 (expanded k).star :=
  ⟨expandedFour k, fun h => flowerNotTait k (Tri.collapse (flower k) (Tri.coverProper h))⟩

theorem p30Index : Cover 4 p30.star ∧ ¬ Cover 3 p30.star :=
  ⟨p30Four, fun h => Tri.noThreePetersen (Tri.collapse Maz.petersen (Tri.coverProper h))⟩

end Bfm.Flower
