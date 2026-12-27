import BergeFulkersonAndCubicMatchingSystems.BfmContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower.Tri

/-- Nonzero three-bit vectors stored as 1 through 7. -/
abbrev Point7 := Fin 7

def label (x : Point7) := x.val + 1

def collinear (a b c : Point7) : Prop := label a ^^^ label b ^^^ label c = 0

/-- The unused line in the normalized case is 123. The two lines
through 1 omitted from the construction are 145 and 167. -/
def enabled (a b c : Point7) : Prop :=
  collinear a b c ∧ (3 < label a ∨ 3 < label b ∨ 3 < label c)

def chosen (i : Fin 5) (x : Point7) : Bool :=
  ((![14,84,164,152,104] : Fin 5 → Nat) i >>> label x) % 2 == 1

theorem selectedOdd : ∀ a b c, collinear a b c → ∀ i,
    ((chosen i a).toNat + (chosen i b).toNat + (chosen i c).toNat) % 2 = 1 := by
  unfold collinear
  decide +kernel

theorem selectSingleton : ∀ a b c, enabled a b c →
    (∃ i, alone (chosen i a) (chosen i c) (chosen i b) = true) ∧
    (∃ i, alone (chosen i b) (chosen i a) (chosen i c) = true) ∧
    (∃ i, alone (chosen i c) (chosen i b) (chosen i a) = true) := by
  unfold enabled collinear
  decide +kernel

theorem selectedFrequency : ∀ a, ∃ i j k, chosen i a = true ∧
    chosen j a = false ∧ chosen k a = false ∧ j ≠ k := by decide +kernel

def coord (i : Fin 3) (x : Point7) : Bool := (label x >>> i.val) % 2 == 1

theorem coordEven : ∀ a b c, collinear a b c → ∀ i,
    ((coord i a).toNat + (coord i b).toNat + (coord i c).toNat) % 2 = 0 := by
  unfold collinear
  decide +kernel

variable {V E : Type}

def FanoMap (g : V → Star E) (p : E → Point7) : Prop :=
  ∀ v, collinear (p (g v).1) (p (g v).2.1) (p (g v).2.2)

def SixLines (g : V → Star E) (p : E → Point7) : Prop :=
  ∀ v, enabled (p (g v).1) (p (g v).2.1) (p (g v).2.2)

theorem fanoFR (G : Maz.Graph V E) (p : E → Point7) (h : FanoMap G.star p) :
    FR (star G) := by
  have hev (i) : EvenRow G.star (fun e => coord i (p e)) := fun v => coordEven _ _ _ (h v) i
  have hc : ∀ a, coord 0 a = true ∨ coord 1 a = true ∨ coord 2 a = true := by decide
  exact (inflationIffFR G).mpr ⟨_,_,_,hev 0,hev 1,hev 2,fun e => hc (p e)⟩

theorem fanoFive (G : Maz.Graph V E) (p : E → Point7) (h : SixLines G.star p) :
    Five (star G) := by
  have hj (i) : Parity G.star (fun e => chosen i (p e)) :=
    fun v => selectedOdd _ _ _ (h v).1 i
  refine ⟨fun i => extendJoin G (fun e => chosen i (p e)), fun i => joinPerfect G (hj i), ?_⟩
  rintro (e | ⟨v,k⟩)
  · obtain ⟨i,j,l,hi,_⟩ := selectedFrequency (p e)
    exact ⟨i,hi⟩
  · have hs := selectSingleton _ _ _ (h v)
    fin_cases k
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2

end Flower.Tri

end Bfm
