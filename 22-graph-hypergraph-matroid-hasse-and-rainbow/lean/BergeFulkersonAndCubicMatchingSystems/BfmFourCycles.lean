import BergeFulkersonAndCubicMatchingSystems.BfmCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

variable {E V : Type}

def timesFour (m : Fin 4 → E → Bool) := Maz.four (fun i => weight (m i))

def doubled (m : Fin 4 → E → Bool) (e : E) := timesFour m e == 2

theorem fourDegree {g : V → Star E} {m : Fin 4 → E → Bool}
    (h : ∀ i, Perfect g (m i)) (v : V) : Maz.degree (timesFour m) (g v) = 4 := by
  have a := h 0 v
  have b := h 1 v
  have c := h 2 v
  have d := h 3 v
  unfold One at a b c d
  simp only [Maz.degree, timesFour, Maz.four, weight]
  omega

theorem fourPositive {m : Fin 4 → E → Bool} (h : ∀ e, ∃ i, m i e = true)
    (e : E) : 1 ≤ timesFour m e := by
  obtain ⟨i, hi⟩ := h e
  simp only [timesFour, Maz.four, weight]
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases eq with rfl | rfl | rfl | rfl <;> rw [hi, show true.toNat = 1 from rfl] <;> omega

theorem fourRange {G : Maz.Graph V E} {m : Fin 4 → E → Bool}
    (h : ∀ i, Perfect G.star (m i)) (hp : ∀ e, 1 ≤ timesFour m e)
    (e : E) : timesFour m e ≤ 2 := by
  have s := fourDegree h (G.left e)
  have a := hp (G.star (G.left e)).1
  have b := hp (G.star (G.left e)).2.1
  have c := hp (G.star (G.left e)).2.2
  have he := (G.incident (G.left e) e).mpr (Or.inl rfl)
  unfold Maz.degree at s
  rcases he with he | he | he <;> rw [he] <;> omega

theorem doublePerfect {g : V → Star E} {m : Fin 4 → E → Bool}
    (h : ∀ i, Perfect g (m i)) (hp : ∀ e, 1 ≤ timesFour m e) :
    Perfect g (doubled m) := by
  intro v
  have s := fourDegree h v
  have a := hp (g v).1
  have b := hp (g v).2.1
  have c := hp (g v).2.2
  unfold Maz.degree at s
  have eq : (timesFour m (g v).1 = 2 ∧ timesFour m (g v).2.1 = 1 ∧ timesFour m (g v).2.2 = 1) ∨
      (timesFour m (g v).1 = 1 ∧ timesFour m (g v).2.1 = 2 ∧ timesFour m (g v).2.2 = 1) ∨
      (timesFour m (g v).1 = 1 ∧ timesFour m (g v).2.1 = 1 ∧ timesFour m (g v).2.2 = 2) := by omega
  rcases eq with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,j,k⟩ <;>
    unfold One doubled <;> rw [i,j,k] <;> rfl

theorem xorEven {g : V → Star E} {m n : E → Bool}
    (h : Perfect g m) (k : Perfect g n) : EvenRow g (fun e => m e ^^ n e) := by
  have localX : ∀ a b c x y z : Bool, a.toNat + b.toNat + c.toNat = 1 →
      x.toNat + y.toNat + z.toNat = 1 →
      ((a ^^ x).toNat + (b ^^ y).toNat + (c ^^ z).toNat) % 2 = 0 := by decide
  exact fun v => localX _ _ _ _ _ _ (h v) (k v)

def rowsCDC (m : Fin 4 → E → Bool) : Fin 5 → E → Bool :=
  ![fun e => m 0 e ^^ doubled m e, fun e => m 1 e ^^ doubled m e,
    fun e => m 2 e ^^ doubled m e, fun e => m 3 e ^^ doubled m e, fun e => !(doubled m e)]

theorem fourToCDC {G : Maz.Graph V E} (h : Cover 4 G.star) : FiveCDC G.star := by
  obtain ⟨m,hm,he⟩ := h
  have hp := fourPositive he
  have hd := doublePerfect hm hp
  refine ⟨rowsCDC m, ?_, fun e => ?_⟩
  · intro i
    fin_cases i
    · exact xorEven (hm 0) hd
    · exact xorEven (hm 1) hd
    · exact xorEven (hm 2) hd
    · exact xorEven (hm 3) hd
    · intro v
      exact (congrArg (· % 2) (complementFactor.mp hd v)).trans rfl
  · have localC : ∀ a b c d : Bool, let n := a.toNat + b.toNat + c.toNat + d.toNat
                                    let t := n == 2
                                    1 ≤ n → n ≤ 2 →
                                      (a ^^ t).toNat + (b ^^ t).toNat + (c ^^ t).toNat +
                                      (d ^^ t).toNat + (!t).toNat = 2 := by decide
    exact localC (m 0 e) (m 1 e) (m 2 e) (m 3 e) (hp e) (fourRange (G := G) hm hp e)

end Bfm
