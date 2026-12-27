import TotalColoringConjecture.TccNumbers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

abbrev Point := Fin 17

def twig (x y : Point) : Bool :=
  decide ((x.val = 0 ∧ 3 ≤ y.val ∧ y.val ≤ 5) ∨ (x.val = 1 ∧ 6 ≤ y.val ∧ y.val ≤ 7) ∨
    (x.val = 2 ∧ 8 ≤ y.val ∧ y.val ≤ 11) ∨ (x.val = 3 ∧ 12 ≤ y.val))

def boundary (x y : Point) := twig x y || twig y x

def frame : SimpleGraph Point where
  Adj x y := boundary x y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

def wholeAdj (x y : Point) : Bool :=
  boundary x y || decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))

def whole : SimpleGraph Point where
  Adj x y := wholeAdj x y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

def fixedV (x : Point) : ℕ :=
  match x.val with
  | 0 | 1 => 0
  | 2 => 5
  | 3 | 8 | 9 | 10 | 11 => 2
  | 4 => 6
  | 6 => 3
  | 7 => 4
  | _ => 7

def fixedE (x y : Point) : ℕ :=
  match max x.val y.val with
  | 3 | 10 => 3
  | 4 | 11 | 14 => 4
  | 5 | 15 => 5
  | 6 | 16 => 6
  | 7 => 7
  | 9 | 13 => 1
  | _ => 0

theorem frameValid : Valid frame 8 fixedV fixedE := by
  constructor
  · constructor
    · exact (by decide +kernel : ∀ x y, boundary x y → fixedE x y = fixedE y x)
    · exact (by decide +kernel : ∀ x y, boundary x y → fixedV x ≠ fixedV y)
    · exact (by decide +kernel : ∀ x y, boundary x y → fixedV x ≠ fixedE x y)
    · exact (by decide +kernel : ∀ x y z, boundary x y → boundary x z →
        fixedE x y = fixedE x z → y = z)
  · decide +kernel
  · exact (by decide +kernel : ∀ x y, boundary x y → fixedE x y < 8)

theorem wholeDegrees : deg whole 0 = 4 ∧ deg whole 1 = 4 ∧ deg whole 2 = 5 ∧
    deg whole 3 = 6 ∧ ∀ x, deg whole x ≤ 6 := by
  let : DecidableRel whole.Adj := fun x y => inferInstanceAs (Decidable (wholeAdj x y = true))
  simp only [deg_eq]
  decide +kernel

theorem frozenDiamond : ¬ ∃ v e, Valid whole 8 v e ∧
    (∀ x : Point, 2 ≤ x.val → v x = fixedV x) ∧
    (∀ x y, frame.Adj x y → e x y = fixedE x y) := by
  rintro ⟨v,e,t,h,g⟩
  have keep : ∀ x y, boundary x y → whole.Adj x y := by
    intro x y q; change wholeAdj x y = true; simp [wholeAdj,q]
  have banV : ∀ x y, boundary x y → 2 ≤ y.val → v x ≠ fixedV y ∧ v x ≠ fixedE x y := by
    intro x y a b
    rw [← h y b,← g x y a]
    exact ⟨t.vert (keep x y a),t.inc (keep x y a)⟩
  have banE : ∀ x y z, whole.Adj x y → boundary x z → y ≠ z → e x y ≠ fixedE x z := by
    intro x y z a b c q
    rw [← g x z b] at q
    exact c (t.inj a (keep x z b) q)
  have xy : whole.Adj 0 1 := by change wholeAdj 0 1 = true; decide +kernel
  have yz : whole.Adj 1 2 := by change wholeAdj 1 2 = true; decide +kernel
  have uv : v 0 ≤ 1 := by
    have a := banV 0 3 (by decide) (by decide)
    have b := banV 0 4 (by decide) (by decide)
    have c := banV 0 5 (by decide) (by decide)
    change v 0 ≠ 2 ∧ v 0 ≠ 3 at a
    change v 0 ≠ 6 ∧ v 0 ≠ 4 at b
    change v 0 ≠ 7 ∧ v 0 ≠ 5 at c
    have := t.vb 0
    omega
  have vv : v 1 ≤ 2 := by
    have a := banV 1 6 (by decide) (by decide)
    have b := banV 1 7 (by decide) (by decide)
    have c := t.vert yz
    rw [h 2 (by decide)] at c
    change v 1 ≠ 3 ∧ v 1 ≠ 6 at a
    change v 1 ≠ 4 ∧ v 1 ≠ 7 at b
    change v 1 ≠ 5 at c
    have := t.vb 1
    omega
  have yx := t.sym xy.symm
  have zy := t.sym yz.symm
  have f : e 0 1 ≤ 2 := by
    have a : e 0 1 ≠ 3 := banE 0 1 3 xy (by decide) (by decide)
    have b : e 0 1 ≠ 4 := banE 0 1 4 xy (by decide) (by decide)
    have c : e 0 1 ≠ 5 := banE 0 1 5 xy (by decide) (by decide)
    have d : e 1 0 ≠ 6 := banE 1 0 6 xy.symm (by decide) (by decide)
    have k : e 1 0 ≠ 7 := banE 1 0 7 xy.symm (by decide) (by decide)
    have := t.eb xy
    omega
  have r : e 1 2 = 2 := by
    have a : e 2 1 ≠ 0 := banE 2 1 8 yz.symm (by decide) (by decide)
    have b : e 2 1 ≠ 1 := banE 2 1 9 yz.symm (by decide) (by decide)
    have c : e 2 1 ≠ 3 := banE 2 1 10 yz.symm (by decide) (by decide)
    have d : e 2 1 ≠ 4 := banE 2 1 11 yz.symm (by decide) (by decide)
    have m := (t.inc yz.symm).symm
    rw [h 2 (by decide)] at m
    change e 2 1 ≠ 5 at m
    have u : e 1 2 ≠ 6 := banE 1 2 6 yz (by decide) (by decide)
    have w : e 1 2 ≠ 7 := banE 1 2 7 yz (by decide) (by decide)
    have := t.eb yz
    omega
  have := t.vert xy
  have := t.inc xy
  have := t.inc xy.symm
  have := t.inc yz
  have : e 1 0 ≠ e 1 2 := fun q => (by decide : (0 : Point) ≠ 2) (t.inj xy.symm yz q)
  omega

end TotalColoringConjecture
