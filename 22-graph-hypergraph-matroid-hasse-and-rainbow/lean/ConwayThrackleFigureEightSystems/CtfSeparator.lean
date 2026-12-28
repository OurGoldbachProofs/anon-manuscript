import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

namespace Separator

inductive Region where
  | first
  | last
  | inside
  | outside
  deriving DecidableEq

def pole (a : Region) : Bool :=
  match a with
  | .first | .last => true
  | _ => false

def across (a b : Region) : Bool :=
  pole a && pole b && a != b

def enters (a b : Region) : Bool :=
  (pole a && b == .inside) || (pole b && a == .inside)

def delta (f : Region → Region → Bool) (a b c : Region) : Bool :=
  f a b ^^ f b c ^^ f c a

def compatible (a b : Region) : Bool :=
  a == b || pole a != pole b

def appears (x a b c : Region) : Bool := x == a || x == b || x == c

theorem across_both (a b c : Region) :
    delta across a b c = true →
      appears .first a b c = true ∧ appears .last a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem enters_one (a b c : Region) :
    delta enters a b c = true →
      appears .first a b c = true ∨ appears .last a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

def wedgeBit (a b c x y z : Region) : Bool :=
  (delta across a b c && delta enters x y z) ^^
  (delta enters a b c && delta across x y z)

theorem cut_left (r x y : Region) (h : compatible x y = true) :
    delta across r x y = true → pole r = true := by
  revert h
  cases r <;> cases x <;> cases y <;> decide

theorem cut_right (r x y : Region) (h : compatible x y = true) :
    delta enters r x y = true → pole r = false := by
  revert h
  cases r <;> cases x <;> cases y <;> decide

theorem common_cut (r a b c d : Region) (h : compatible a b = true)
    (g : compatible c d = true) : wedgeBit r a b r c d = false := by
  have h₁ := cut_left r a b h
  have h₂ := cut_left r c d g
  have h₃ := cut_right r a b h
  have h₄ := cut_right r c d g
  unfold wedgeBit
  cases h₅ : pole r
  · have u : delta across r a b = false := Bool.eq_false_iff.mpr
      (fun p => Bool.false_ne_true (h₅.symm.trans (h₁ p)))
    have v : delta across r c d = false := Bool.eq_false_iff.mpr
      (fun p => Bool.false_ne_true (h₅.symm.trans (h₂ p)))
    simp [u,v]
  · have u : delta enters r a b = false := Bool.eq_false_iff.mpr
      (fun p => Bool.false_ne_true ((h₃ p).symm.trans h₅))
    have v : delta enters r c d = false := Bool.eq_false_iff.mpr
      (fun p => Bool.false_ne_true ((h₄ p).symm.trans h₅))
    simp [u,v]

theorem separated_product (a b c x y z : Region)
    (f : appears .first a b c = true → appears .first x y z = false)
    (l : appears .last a b c = true → appears .last x y z = false) :
    (delta across a b c && delta enters x y z) = false := by
  cases h : delta across a b c
  · rfl
  obtain ⟨hf,hl⟩ := across_both a b c h
  have aux : delta enters x y z = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    rcases enters_one x y z e with p|p
    · exact Bool.false_ne_true ((f hf).symm.trans p)
    · exact Bool.false_ne_true ((l hl).symm.trans p)
  simp [aux]

theorem disjoint_triangles (a b c x y z : Region)
    (f : appears .first a b c = true → appears .first x y z = false)
    (l : appears .last a b c = true → appears .last x y z = false) :
    wedgeBit a b c x y z = false := by
  have rev : ∀ p q : Bool, (p = true → q = false) → q = true → p = false := by
    intro p q
    cases p <;> cases q <;> decide
  have a₀ := separated_product a b c x y z f l
  have b₀ := separated_product x y z a b c (rev _ _ f) (rev _ _ l)
  unfold wedgeBit
  rw [a₀, Bool.and_comm, b₀]
  rfl

theorem diagonal :
    wedgeBit .first .last .outside .outside .first .inside = true := by decide

theorem other_pair (a b c x y z : Region)
    (h : delta across a b c = false) (g : delta across x y z = false) :
    wedgeBit a b c x y z = false := by simp [wedgeBit,h,g]

theorem tetrahedron (f : Region → Region → Bool) (sym : ∀ a b, f a b = f b a)
    (a b c d : Region) :
    (delta f a b c ^^ delta f a b d) = (delta f a c d ^^ delta f b c d) := by
  unfold delta
  rw [sym c a, sym d a, sym d b]
  generalize f a b = u
  generalize f a c = v
  generalize f a d = w
  generalize f b c = i
  generalize f b d = j
  generalize f c d = k
  cases u <;> cases v <;> cases w <;> cases i <;> cases j <;> cases k <;> decide

end Separator

end ConwayThrackleFigureEightSystems
