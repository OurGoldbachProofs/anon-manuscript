import BergeFulkersonAndCubicMatchingSystems.BfmFlowerInflation
import BergeFulkersonAndCubicMatchingSystems.BfmFourCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower.Tri

variable {V E : Type}

def Parity (g : V → Star E) (j : E → Bool) : Prop :=
  ∀ v, Maz.degree (weight j) (g v) % 2 = 1

def FourJoins (g : V → Star E) : Prop :=
  ∃ j : Fin 4 → E → Bool, (∀ i, Parity g (j i)) ∧
    ∀ e, 1 ≤ timesFour j e ∧ timesFour j e ≤ 2

def joinRows (c : Fin 5 → E → Bool) (i : Fin 4) (e : E) : Bool :=
  c i.castSucc e == c 4 e

theorem joinParity {g : V → Star E} {a b : E → Bool} (ha : EvenRow g a) (hb : EvenRow g b) :
    Parity g (fun e => a e == b e) := by
  have t : ∀ l m n x y w : Bool, (l.toNat + m.toNat + n.toNat) % 2 = 0 →
      (x.toNat + y.toNat + w.toNat) % 2 = 0 →
      ((l == x).toNat + (m == y).toNat + (n == w).toNat) % 2 = 1 := by decide
  exact fun v => t _ _ _ _ _ _ (ha v) (hb v)

theorem cdcJoins {g : V → Star E} : FiveCDC g → FourJoins g := by
  rintro ⟨c,h,e⟩
  have t : ∀ a b d x y : Bool, a.toNat + b.toNat + d.toNat + x.toNat + y.toNat = 2 →
      let n := (a == y).toNat + (b == y).toNat + (d == y).toNat + (x == y).toNat
      1 ≤ n ∧ n ≤ 2 := by decide
  exact ⟨joinRows c, fun i => joinParity (h i.castSucc) (h 4), fun k =>
    t (c 0 k) (c 1 k) (c 2 k) (c 3 k) (c 4 k) (e k)⟩

def alone (a b c : Bool) := a && !b && !c

def extendJoin (G : Maz.Graph V E) (j : E → Bool) : Line V E → Bool
  | .inl e => j e
  | .inr (v,i) => alone (j (slot (G.star v) i)) (j (slot (G.star v) (back i)))
      (j (slot (G.star v) (front i)))

theorem joinPerfect (G : Maz.Graph V E) {j : E → Bool} (h : Parity G.star j) :
    Perfect (star G) (extendJoin G j) := by
  have test : ∀ a b c : Bool, (a.toNat + b.toNat + c.toNat) % 2 = 1 →
      a.toNat + (alone c b a).toNat + (alone b a c).toNat = 1 ∧
      b.toNat + (alone a c b).toNat + (alone c b a).toNat = 1 ∧
      c.toNat + (alone b a c).toNat + (alone a c b).toNat = 1 := by decide
  rintro ⟨v,i⟩
  have hv := test (j (G.star v).1) (j (G.star v).2.1) (j (G.star v).2.2) (h v)
  fin_cases i
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2

theorem joinWitness (j : Fin 4 → E → Bool) (a b c : E)
    (ho : ∀ i, ((j i a).toNat + (j i b).toNat + (j i c).toNat) % 2 = 1)
    (he : ∀ e, 1 ≤ timesFour j e ∧ timesFour j e ≤ 2) :
    ∃ i, alone (j i a) (j i b) (j i c) = true := by
  by_contra hn
  have test : ∀ x y w : Bool, (x.toNat + y.toNat + w.toNat) % 2 = 1 →
      alone x y w ≠ true → x.toNat + 1 ≤ y.toNat + w.toNat := by decide
  have hk (i : Fin 4) := test (j i a) (j i b) (j i c) (ho i) (fun h => hn ⟨i,h⟩)
  have p := hk 0
  have q := hk 1
  have r₀ := hk 2
  have s := hk 3
  have ha := (he a).1
  have hb := (he b).2
  have hc := (he c).2
  simp only [timesFour, Maz.four, weight] at ha hb hc
  omega

theorem joinsFour {G : Maz.Graph V E} (h : FourJoins G.star) : Cover 4 (star G) := by
  obtain ⟨j,hj,he⟩ := h
  refine ⟨fun i => extendJoin G (j i), fun i => joinPerfect G (hj i), ?_⟩
  rintro (e | ⟨v,i⟩)
  · have pos := (he e).1
    by_contra hn
    have hf (k : Fin 4) : j k e = false := Bool.eq_false_iff.mpr fun eq => hn ⟨k,eq⟩
    simp [timesFour, Maz.four, weight, hf] at pos
  · refine joinWitness j (slot (G.star v) i) (slot (G.star v) (back i))
      (slot (G.star v) (front i)) ?_ he
    intro k
    have hs := hj k v
    simp only [Maz.degree, weight] at hs
    fin_cases i <;> simp [slot, back, front] <;> omega

theorem collapseEven (G : Maz.Graph V E) {c : Line V E → Bool} (h : EvenRow (star G) c) :
    EvenRow G.star (fun e => c (.inl e)) := by
  have t : ∀ a b d x y w : Bool,
      (a.toNat + w.toNat + y.toNat) % 2 = 0 →
      (b.toNat + x.toNat + w.toNat) % 2 = 0 →
      (d.toNat + y.toNat + x.toNat) % 2 = 0 →
      (a.toNat + b.toNat + d.toNat) % 2 = 0 := by decide
  exact fun v => t (c (.inl (G.star v).1)) (c (.inl (G.star v).2.1)) (c (.inl (G.star v).2.2))
    (c (.inr (v,0))) (c (.inr (v,1))) (c (.inr (v,2))) (h (v,0)) (h (v,1)) (h (v,2))

theorem inflationIffCDC [DecidableEq E] (G : Maz.Graph V E) :
    Cover 4 (inflate G).star ↔ FiveCDC G.star := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := fourToCDC (G := inflate G) h
    exact ⟨fun i e => c i (.inl e), fun i => collapseEven G (hc i), fun e => he (.inl e)⟩
  · exact fun h => joinsFour (G := G) (cdcJoins h)

end Flower.Tri

end Bfm
