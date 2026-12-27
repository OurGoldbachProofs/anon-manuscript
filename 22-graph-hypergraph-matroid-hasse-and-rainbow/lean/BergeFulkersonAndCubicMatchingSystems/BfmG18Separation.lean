import BergeFulkersonAndCubicMatchingSystems.BfmG18Cuts
import BergeFulkersonAndCubicMatchingSystems.BfmTriangleContract
import BergeFulkersonAndCubicMatchingSystems.BfmOrientedPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower

def keep (D : Fin 6 → Fin 27 → Dir) (i : Fin 6) (e : Fin 15) : Dir :=
  D i ⟨e.val, by omega⟩

theorem outwardBalanced {E V : Type} [DecidableEq V] {D : Fin 6 → E → Dir}
    (hb : ∀ e, Balanced (fun i => D i e)) (t : E → V) (v : V) (e : E) :
    Balanced (fun i => outward t (D i) v e) := by
  by_cases h : t e = v
  · simpa only [outward, ite_eq_left h] using hb e
  · simpa only [outward, ite_eq_right h] using balTurn (hb e)

theorem expandSite (D : Fin 6 → Fin 27 → Dir)
    (hb : ∀ e, Balanced (fun i => D i e)) (v : Fin 10) (x y w : Fin 27)
    (ht : ∀ i, Triangle (atVertex Maz.ps Maz.pl (keep D i) v) (D i x) (D i y) (D i w)) :
    (∀ i, Legal (atVertex Maz.ps Maz.pl (keep D i) v)) ∧
    Function.Injective (fun i => atVertex Maz.ps Maz.pl (keep D i) v) := by
  have hk (e : Fin 15) : Balanced (fun i => keep D i e) := hb ⟨e.val, by omega⟩
  have h := contractLegal _ _ _ _ ht
    (outwardBalanced (D := keep D) hk Maz.pl v (Maz.ps v).1)
    (outwardBalanced (D := keep D) hk Maz.pl v (Maz.ps v).2.1)
    (outwardBalanced (D := keep D) hk Maz.pl v (Maz.ps v).2.2)
  exact ⟨h, contractInjective _ _ _ _ ht (hb x) (hb y) (hb w) h⟩

theorem forbidden18 : ¬ Directed G18.star G18.tail := by
  rintro ⟨D, hv, hb⟩
  have a := expandSite D hb 0 15 16 17 (fun i => ⟨hv i 0, hv i 10, hv i 11⟩)
  have b := expandSite D hb 1 18 19 20 (fun i => ⟨hv i 1, hv i 12, hv i 13⟩)
  have c := expandSite D hb 2 21 22 23 (fun i => ⟨hv i 2, hv i 14, hv i 15⟩)
  have d := expandSite D hb 6 24 25 26 (fun i => ⟨hv i 6, hv i 16, hv i 17⟩)
  apply noDirectedPetersen
  refine ⟨keep D, ?_, fun e => hb ⟨e.val, by omega⟩, ?_⟩
  · intro i v
    fin_cases v
    · exact a.1 i
    · exact b.1 i
    · exact c.1 i
    · exact hv i 3
    · exact hv i 4
    · exact hv i 5
    · exact d.1 i
    · exact hv i 7
    · exact hv i 8
    · exact hv i 9
  · rintro v (rfl | rfl | rfl | rfl)
    · exact a.2
    · exact b.2
    · exact c.2
    · exact d.2

end Flower

namespace G18

/-- Every matching extends by its opposite edge in each inserted triangle. -/
def origin : Fin 27 → Fin 15 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,0,4,10,0,1,11,1,2,12,6,9,11]

def row (i : Fin 6) (e : Fin 27) : Bool := Maz.pTable i (origin e) == 1

theorem bf : BF star := by
  refine ⟨row, ?_, ?_⟩
  · unfold Perfect One
    decide +kernel
  · unfold Twice
    decide +kernel

theorem separation :
    Maz.Simple graph ∧ Maz.Bridgeless graph ∧ BF graph.star ∧ Five graph.star ∧
    FR graph.star ∧ ¬ Flower.Directed graph.star graph.left :=
  ⟨simple, bridgeless, bf, bfFive bf, bfFR bf, Flower.forbidden18⟩

end G18

end Bfm
