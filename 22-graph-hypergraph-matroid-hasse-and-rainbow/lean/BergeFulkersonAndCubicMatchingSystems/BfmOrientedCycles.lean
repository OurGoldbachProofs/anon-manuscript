import BergeFulkersonAndCubicMatchingSystems.BfmG18Separation
import BergeFulkersonAndCubicMatchingSystems.BfmG52Separation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower

/-- At a cubic vertex an Eulerian orientation either skips the vertex
or sends one arc each way. -/
def Circulates (s : Star Dir) : Prop :=
  (s.1 == Dir.f).toNat + (s.2.1 == Dir.f).toNat + (s.2.2 == Dir.f).toNat =
  (s.1 == Dir.r).toNat + (s.2.1 == Dir.r).toNat + (s.2.2 == Dir.r).toNat

theorem circulationOptions (s : Star Dir) (h : Circulates s) :
    1 ≤ hits s ∧ (hits s = 1 → Legal s) := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> revert h <;> unfold Circulates <;> decide

theorem legalCirculates {s : Star Dir} (h : Legal s) : Circulates s :=
  h.2.1.trans h.2.2.symm

variable {V E : Type} [DecidableEq V]

/-- Six oriented even subgraphs. A zero direction means absence from the row.
Only the two directed multiplicities are prescribed. -/
def O6C4C (g : V → Star E) (t : E → V) : Prop :=
  ∃ D : Fin 6 → E → Dir, (∀ i v, Circulates (atVertex g t (D i) v)) ∧
    ∀ e, count6 (fun i => isD .f (D i e)) = 2 ∧ count6 (fun i => isD .r (D i e)) = 2

theorem splitDir (d : Dir) : isD .z d + isD .f d + isD .r d = 1 := by cases d <;> rfl

theorem directedBalance (s : Fin 6 → Dir)
    (a : count6 (fun i => isD .f (s i)) = 2)
    (b : count6 (fun i => isD .r (s i)) = 2) : Balanced s := by
  refine ⟨?_, a, b⟩
  change count6 (fun i => isD .z (s i)) = 2
  simp only [count6] at a b ⊢
  have p₀ := splitDir (s 0)
  have p₁ := splitDir (s 1)
  have p₂ := splitDir (s 2)
  have p₃ := splitDir (s 3)
  have p₄ := splitDir (s 4)
  have p₅ := splitDir (s 5)
  omega

theorem fillsStar {s : Fin 6 → Star Dir}
    (hc : ∀ i, Circulates (s i))
    (ha : Balanced (fun i => (s i).1))
    (hb : Balanced (fun i => (s i).2.1))
    (hd : Balanced (fun i => (s i).2.2)) : ∀ i, Legal (s i) := by
  have eq : count6 (fun i => hits (s i)) = 6 := by
    have a := ha.1
    have b := hb.1
    have c := hd.1
    simp only [Twice] at a b c
    simp only [count6, hits]
    omega
  exact fun i => (circulationOptions _ (hc i)).2
    (fullHits _ (fun j => (circulationOptions _ (hc j)).1) eq i)

theorem orientationIff (g : V → Star E) (t : E → V) : O6C4C g t ↔ Directed g t := by
  constructor
  · rintro ⟨D, hv, he⟩
    have h (e : E) : Balanced (fun i => D i e) := directedBalance _ (he e).1 (he e).2
    refine ⟨D, fun i v => ?_, h⟩
    have k := outwardBalanced (D := D) h t v
    exact fillsStar (s := fun j => atVertex g t (D j) v) (fun j => hv j v)
      (k (g v).1) (k (g v).2.1) (k (g v).2.2) i
  · rintro ⟨D, hv, he⟩
    exact ⟨D, fun i v => legalCirculates (hv i v), fun e => (he e).2⟩

theorem noO6C4C18 : ¬ O6C4C G18.star G18.tail :=
  fun h => forbidden18 ((orientationIff _ _).mp h)

theorem yesO6C4C52 : O6C4C G52.star G52.tail :=
  (orientationIff _ _).mpr G52.oriented

theorem counterexample :
    ∃ G : Maz.Graph (Fin 18) (Fin 27),
      Maz.Simple G ∧ Maz.Bridgeless G ∧ BF G.star ∧ ¬ O6C4C G.star G.left :=
  ⟨G18.graph, G18.simple, G18.bridgeless, G18.bf, noO6C4C18⟩

end Flower

end Bfm
