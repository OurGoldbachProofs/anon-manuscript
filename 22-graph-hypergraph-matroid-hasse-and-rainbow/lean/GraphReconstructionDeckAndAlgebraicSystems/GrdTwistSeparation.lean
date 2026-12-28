import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

-- Use a zero row and column at the deleted vertex.
def twistTrim (b : Bool) (v i j : Joint) : Bool :=
  i != v && j != v && jointEdge b i j

def twistTrimDegree (b : Bool) (v i : Joint) : ℕ :=
  ∑ j : Joint, if twistTrim b v i j then 1 else 0

theorem twistTrimMap (v : Joint) (p : Equiv.Perm Joint)
    (hp : ∀ i j, i ≠ 4 → j ≠ 4 →
      ((jointGraph false).Adj i j ↔ (jointGraph true).Adj (p i) (p j)))
    (he : p 4 = v) (i j : Joint) :
    twistTrim false 4 i j ↔ twistTrim true v (p i) (p j) := by
  subst v
  simp only [twistTrim, Bool.and_eq_true, bne_iff_ne, p.injective.ne_iff]
  exact and_congr_right fun h => hp i j h.1 h.2

theorem twistTrimDegreeMap (v : Joint) (p : Equiv.Perm Joint)
    (hp : ∀ i j, twistTrim false 4 i j ↔ twistTrim true v (p i) (p j)) (i : Joint) :
    twistTrimDegree false 4 i = twistTrimDegree true v (p i) := by
  apply Fintype.sum_equiv p
  exact fun j => if_congr (hp i j) rfl rfl

theorem twistTrimLeft :
    twistTrimDegree false 4 0 = 6 ∧
    ∀ x : Joint, twistTrimDegree false 4 x = 6 → ∀ i j : Joint,
      twistTrim false 4 x i → twistTrim false 4 i j → twistTrimDegree false 4 j ≠ 1 := by
  decide +kernel

theorem twistTrimRight : ∀ v : Joint,
    (∀ x : Joint, twistTrimDegree true v x ≠ 6) ∨
      ∃ x : Joint, twistTrimDegree true v x = 6 ∧ ∃ i j : Joint,
        twistTrim true v x i ∧ twistTrim true v i j ∧ twistTrimDegree true v j = 1 := by
  decide +kernel

theorem twistNoMatchingCard (v : Joint) :
    ¬ CardIso (jointGraph false) (jointGraph true) 4 v := by
  rintro ⟨p,he,hp⟩
  have hr := twistTrimMap v p hp he
  have hd := twistTrimDegreeMap v p hr
  rcases twistTrimRight v with bad | ⟨x,hx,i,j,hxi,hij,hj⟩
  · exact bad (p 0) ((hd 0).symm.trans twistTrimLeft.1)
  · obtain ⟨a,rfl⟩ := p.surjective x
    obtain ⟨b,rfl⟩ := p.surjective i
    obtain ⟨c,rfl⟩ := p.surjective j
    exact twistTrimLeft.2 a ((hd a).trans hx) b c ((hr a b).mpr hxi)
      ((hr b c).mpr hij) ((hd c).trans hj)

theorem twistDistinctVertexDeck : ¬ SameVDeck (jointGraph false) (jointGraph true) := by
  rintro ⟨p,h⟩
  exact twistNoMatchingCard (p 4) (h 4)

end GraphReconstructionDeckAndAlgebraicSystems
