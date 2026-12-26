import Mathlib.Combinatorics.SimpleGraph.Clique
import GraphMatroidZenithCore.CliqueField
import GraphMatroidZenithCore.CliqueBlocks

/-! Isolated vertices exclude out-of-range labels. Matched pairs exclude nonedges,
including the diagonal of a simple graph. Each test has exactly q−1 copies. -/

namespace GraphMatroidZenith
open Finset Matrix

variable {n k q : ℕ} (G : SimpleGraph (Fin n))

def OrderedClique (k : ℕ) (f : Fin k → Fin n) : Prop :=
  ∀ i j, i < j → G.Adj (f i) (f j)

theorem orderedClique_iff :
    (∃ f, OrderedClique G k f) ↔ ∃ t, G.IsNClique k t := by
  constructor
  · rintro ⟨f,h⟩
    have hadj (i j : Fin k) (hne : i ≠ j) : G.Adj (f i) (f j) :=
      hne.lt_or_gt.elim (h i j) (fun e => (h j i e).symm)
    have hi : Function.Injective f := by
      intro i j he
      by_contra hne
      exact (hadj i j hne).ne he
    refine ⟨univ.image f,?_,?_⟩
    · intro x hx y hy hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hadj i j (fun e => hne (congrArg f e))
    · rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · rintro ⟨t,h⟩
    let e := t.equivFinOfCardEq h.2
    refine ⟨fun i => e.symm i,?_⟩
    intro i j hij
    exact h.1 (e.symm i).property (e.symm j).property
      (fun he => hij.ne (e.symm.injective (Subtype.ext he)))

abbrev OutsideTest (n k q : ℕ) := Fin k × { a : ZMod q // n ≤ a.val }
abbrev AbsentTest (k : ℕ) :=
  { w : (Fin k × Fin k) × Fin n × Fin n // w.1.1 < w.1.2 ∧ ¬G.Adj w.2.1 w.2.2 }

abbrev UnaryCopies (n k q : ℕ) := OutsideTest n k q × Fin (q-1)
abbrev BinaryCopies (k q : ℕ) := AbsentTest G k × Fin (q-1)
abbrev CliqueSwitch (k q : ℕ) := TestSwitch (UnaryCopies n k q) (BinaryCopies G k q)
abbrev CliqueStage (k q : ℕ) := UnaryCopies n k q ⊕ BinaryCopies G k q

def cliqueSlot : CliqueSwitch G k q → Fin k
  | .inl e => e.1.1
  | .inr (i,e) => if i = 0 then e.1.val.1.1 else e.1.val.1.2

theorem cliqueSlot_stage {x y : CliqueSwitch G k q} (hs : cliqueSlot G x = cliqueSlot G y)
    (ht : switchStage x = switchStage y) : x = y := by
  rcases x with i|⟨a,e⟩ <;> rcases y with j|⟨b,f⟩ <;> simp [switchStage] at ht
  · exact congrArg _ ht
  · subst f
    have h := e.1.property.1
    have he : a = b := by
      simp only [cliqueSlot] at hs
      split at hs <;> split at hs <;> omega
    rw [he]

variable [Fact q.Prime]

def cliqueShift (α : ZMod q) : CliqueSwitch G k q → ZMod q
  | .inl e => -e.1.2.val
  | .inr (i,e) =>
    if i = 0 then α - e.1.val.2.1.val else α⁻¹ - e.1.val.2.2.val

def instantiateSwitches (α : ZMod q) (y : Fin k → ZMod q) (i : CliqueSwitch G k q) :=
  y (cliqueSlot G i) + cliqueShift G α i

def unaryFactor (n : ℕ) (y : Fin k → ZMod q) (a : OutsideTest n k q) :=
  y a.1 + -a.2.val

def binaryFactor (α : ZMod q) (y : Fin k → ZMod q) (a : AbsentTest G k) :=
  (y a.val.1.1 + (α - a.val.2.1.val)) * (y a.val.1.2 + (α⁻¹ - a.val.2.2.val)) - 1

def AcceptedTests (α : ZMod q) (y : Fin k → ZMod q) : Prop :=
  (∀ a, unaryFactor n y a ≠ 0) ∧ ∀ a, binaryFactor G α y a ≠ 0

theorem unary_ok (y : Fin k → ZMod q) :
    (∀ a, unaryFactor n y a ≠ 0) ↔ ∀ i, (y i).val < n := by
  constructor
  · intro h i
    by_contra! he
    exact h (i,⟨y i, he⟩) (add_neg_cancel _)
  · intro h a hbad
    have he : y a.1 = a.2.val := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hbad)
    exact (h a.1).not_ge (he.symm ▸ a.2.property : n ≤ (y a.1).val)

theorem binary_ok {α : ZMod q} (ha : SeparatesPairs n α) (f : Fin k → Fin n) :
    (∀ a, binaryFactor G α (fun i => ((f i).val : ZMod q)) a ≠ 0) ↔ OrderedClique G k f := by
  constructor
  · intro h i j hij
    by_contra he
    exact h ⟨((i,j),f i,f j),hij,he⟩ ((ha.2 _ _ _ _).mpr ⟨rfl,rfl⟩)
  · intro h a he
    obtain ⟨he1,he2⟩ := (ha.2 (f a.val.1.1) (f a.val.1.2) a.val.2.1 a.val.2.2).mp he
    have hh := h _ _ a.property.1
    rw [he1,he2] at hh
    exact a.property.2 hh

theorem accepted_iff {α : ZMod q} (ha : SeparatesPairs n α) (hq : n ≤ q) (y : Fin k → ZMod q) :
    AcceptedTests G α y ↔
      ∃ f, OrderedClique G k f ∧ y = fun i => ((f i).val : ZMod q) := by
  constructor
  · rintro ⟨hy,he⟩
    let f : Fin k → Fin n := fun i => ⟨(y i).val,(unary_ok y).mp hy i⟩
    have hh : y = fun i => ((f i).val : ZMod q) :=
      funext fun i => (ZMod.natCast_zmod_val (y i)).symm
    refine ⟨f,(binary_ok G ha f).mp ?_,hh⟩
    rw [← hh]
    exact he
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(unary_ok _).mpr ?_,(binary_ok G ha f).mpr hf⟩
    intro i
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((f i).isLt.trans_le hq)]
    exact (f i).isLt

variable [DecidableRel G.Adj]

set_option synthInstance.maxSize 1024

abbrev cliqueMatrix (k q : ℕ) [Fact q.Prime] :=
  testMatrix (UnaryCopies n k q) (BinaryCopies G k q) (ZMod q)

theorem cliqueFactors (α : ZMod q) (y : Fin k → ZMod q) :
    (cliqueMatrix G k q + diagonal (instantiateSwitches G α y)).det =
      (∏ a, unaryFactor n y a ^ (q-1)) * ∏ a, binaryFactor G α y a ^ (q-1) := by
  rw [testMatrix_det]
  congr 1
  · rw [Fintype.prod_prod_type]
    simp [instantiateSwitches,cliqueShift,cliqueSlot,unaryFactor]
  · rw [Fintype.prod_prod_type]
    simp [instantiateSwitches,cliqueShift,cliqueSlot,binaryFactor]

theorem cliqueReadout (α : ZMod q) (y : Fin k → ZMod q) :
    let d := (cliqueMatrix G k q + diagonal (instantiateSwitches G α y)).det
    (d = 1 ↔ AcceptedTests G α y) ∧ (d ≠ 0 ↔ AcceptedTests G α y) := by
  dsimp only
  rw [cliqueFactors]
  have hp : q.Prime := Fact.out
  have hq : q-1 ≠ 0 := by have := hp.two_le; omega
  have hnz :
      (∏ a, unaryFactor n y a ^ (q-1)) * (∏ a, binaryFactor G α y a ^ (q-1)) ≠ 0 ↔
        AcceptedTests G α y := by
    simp [prod_ne_zero_iff,AcceptedTests,hq]
  refine ⟨⟨fun h => hnz.mp (h ▸ one_ne_zero),?_⟩,hnz⟩
  rintro ⟨hu,he⟩
  rw [Fintype.prod_eq_one _ (fun a => ZMod.pow_card_sub_one_eq_one (hu a)),
    Fintype.prod_eq_one _ (fun a => ZMod.pow_card_sub_one_eq_one (he a)),mul_one]

end GraphMatroidZenith
