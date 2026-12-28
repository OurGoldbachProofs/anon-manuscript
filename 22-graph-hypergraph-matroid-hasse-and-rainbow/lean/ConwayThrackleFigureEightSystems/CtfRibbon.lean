import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

variable {E : Type}

structure TriangleRow (E : Type) where
  zero : E → E → E → Prop
  swap : ∀ {a b c}, zero a b c → zero b a c
  turn : ∀ {a b c}, zero a b c → zero b c a
  double : ∀ a b, zero a b b
  fill : ∀ {u a b c}, zero u a b → zero u b c → zero u c a → zero a b c

theorem TriangleRow.back (R : TriangleRow E) {x y z : E}
    (h : R.zero x y z) : R.zero x z y :=
  R.turn (R.swap h)

theorem TriangleRow.join (R : TriangleRow E) {x y z w : E}
    (a : R.zero x y z) (b : R.zero x z w) (c : R.zero y z w) :
    R.zero x y w :=
  R.fill (R.turn (R.turn a)) (R.swap c) (R.turn b)

def Away (a b r x : E) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ r

inductive Along (adj : E → E → Prop) (ok : E → Prop) (x : E) : E → Prop
  | start : ok x → Along adj ok x x
  | more {y z} : Along adj ok x y → adj y z → ok z → Along adj ok x z

theorem along_end {A : E → E → Prop} {ok : E → Prop} {x y : E}
    (h : Along A ok x y) : ok y := by
  cases h with
  | start hx => exact hx
  | more _ _ hz => exact hz

structure SplitTour (A : E → E → Prop) (a b r : E) where
  p : E
  q : E
  u : E
  v : E
  leftEnd : A a p
  rightEnd : A b q
  leftGap : A u r
  rightGap : A r v
  leftArc : Along A (Away a b r) p u
  rightArc : Along A (Away a b r) q v
  cover : ∀ d, Away a b r d → Along A (Away a b r) p d ∨ Along A (Away a b r) q d

structure RibbonTests (E : Type) where
  adj : E → E → Prop
  rev : ∀ {a b}, adj a b → adj b a
  distinct : ∀ {a b}, adj a b → a ≠ b
  connected : ∀ x y, Along adj (fun _ => True) x y
  reg : E → E → E → Prop
  symReg : ∀ {a b r}, reg a b r → reg b a r
  apart : ∀ {a b r}, reg a b r → ¬adj a r
  tour : ∀ {a b r}, adj a b → reg a b r → SplitTour adj a b r
  row : E → E → E → TriangleRow E
  reflect : ∀ {a b r x y z}, (row a b r).zero x y z → (row x y z).zero a b r
  triangle : ∀ {a b r x y z}, adj a b → reg a b r →
    Away a b r x → Away a b r y → Away a b r z → (row a b r).zero x y z
  cut : ∀ {a b r x y}, adj a b → reg a b r → adj x y → (row a b r).zero r x y
  overlap : ∀ {a b r x y z}, adj a b → reg a b r → adj x y → ¬reg x y z →
    (z = a ∨ z = b ∨ x = a ∨ y = r) → (row a b r).zero x y z
  corners : ∀ {a b r x y z}, adj a b → ¬reg a b r → adj x y → ¬reg x y z →
    (row a b r).zero x y z

namespace RibbonTests

variable (T : RibbonTests E) {a b r x y z : E}

theorem along_external (ha : T.adj a b) (hr : T.reg a b r)
    (hx : Away a b r x) (h : Along T.adj (Away a b r) y z)
    (start : (T.row a b r).zero r x y) : (T.row a b r).zero r x z := by
  induction h with
  | start => exact start
  | more arc step good ih =>
    exact (T.row a b r).join ih (T.cut ha hr step)
      (T.triangle ha hr hx (along_end arc) good)

theorem external (ha : T.adj a b) (hr : T.reg a b r)
    (hx : Away a b r x) (hy : Away a b r y) : (T.row a b r).zero r x y := by
  let S := T.tour ha hr
  let R := T.row a b r
  have aux : ∀ {j k}, Along T.adj (Away a b r) j k → Away a b r j := by
    intro j k hk
    induction hk with
    | start h => exact h
    | more _ _ _ ih => exact ih
  have hp := aux S.leftArc
  have hq := aux S.rightArc
  have hu := along_end S.leftArc
  have hv := along_end S.rightArc
  have gap : R.zero r S.u S.v :=
    R.swap (T.overlap ha hr S.leftGap (fun h => T.apart (T.symReg h) S.rightGap)
      (Or.inr (Or.inr (Or.inr rfl))))
  have hup := T.along_external ha hr hp S.leftArc (R.double r S.p)
  have hvq := T.along_external ha hr hq S.rightArc (R.double r S.q)
  have hpv := R.join hup gap (T.triangle ha hr hp hu hv)
  have hpq := R.join hpv (R.back hvq) (T.triangle ha hr hp hv hq)
  have allp : ∀ j, Away a b r j → R.zero r S.p j := by
    intro j hj
    rcases S.cover j hj with h | h
    · exact T.along_external ha hr hp h (R.double r S.p)
    · exact T.along_external ha hr hp h hpq
  exact R.join (R.back (allp x hx)) (allp y hy) (T.triangle ha hr hx hp hy)

theorem pivot_step (ha : T.adj a b) (hr : T.reg a b r)
    (hx : Away a b r x) (hy : Away a b r y) (e : T.adj x y) :
    (T.row a b r).zero a x y := by
  by_cases h : T.reg x y a
  · have ne : b ≠ a := by
      intro he
      subst b
      exact T.distinct ha rfl
    have nr : r ≠ a := by
      intro he
      subst r
      exact T.apart (T.symReg hr) (T.rev ha)
    apply (T.row a b r).turn
    apply (T.row a b r).turn
    exact T.reflect (T.external e h ⟨hx.2.1.symm, hy.2.1.symm, ne⟩
      ⟨hx.2.2.symm, hy.2.2.symm, nr⟩)
  · exact (T.row a b r).turn ((T.row a b r).turn (T.overlap ha hr e h (Or.inl rfl)))

theorem pivot (ha : T.adj a b) (hr : T.reg a b r)
    (hx : Away a b r x) : (T.row a b r).zero r a x := by
  let S := T.tour ha hr
  let R := T.row a b r
  have left : R.zero r a S.p := T.cut ha hr S.leftEnd
  have endCap : R.zero a b S.q :=
    T.overlap ha hr ha (fun h => T.apart (T.symReg h) S.rightEnd) (Or.inr (Or.inr (Or.inl rfl)))
  have right : R.zero r a S.q :=
    R.join (T.cut ha hr ha) (T.cut ha hr S.rightEnd) endCap
  have walk : ∀ {i j}, Along T.adj (Away a b r) i j → R.zero r a i → R.zero r a j := by
    intro i j hj hi
    induction hj with
    | start => exact hi
    | more prev step good ih =>
      exact R.join ih (T.cut ha hr step) (T.pivot_step ha hr (along_end prev) good step)
  rcases S.cover x hx with h | h
  · exact walk h left
  · exact walk h right

theorem cone (ha : T.adj a b) (hr : T.reg a b r) (x : E) :
    (T.row a b r).zero r a x := by
  let R := T.row a b r
  by_cases h : x = a
  · subst x
    exact R.double r a
  by_cases g : x = b
  · subst x
    exact T.cut ha hr ha
  by_cases k : x = r
  · subst x
    exact R.swap (R.double a r)
  exact T.pivot ha hr ⟨h, g, k⟩

theorem radial (ha : T.adj a b) (hr : T.reg a b r) (x y : E) :
    (T.row a b r).zero r x y := by
  let R := T.row a b r
  have single : ∀ {j k}, ¬Away a b r j → R.zero r j k := by
    intro j k hj
    by_cases h : j = a
    · subst j
      exact T.cone ha hr k
    by_cases g : j = b
    · subst j
      exact T.reflect ((T.row r b k).swap (T.reflect (T.cone (T.rev ha) (T.symReg hr) k)))
    have e : j = r := Classical.byContradiction fun d => hj ⟨h, g, d⟩
    subst j
    exact R.turn (R.double k r)
  by_cases hx : Away a b r x
  · by_cases hy : Away a b r y
    · exact T.external ha hr hx hy
    · exact R.back (single hy)
  · exact single hx

theorem regular_row (ha : T.adj a b) (hr : T.reg a b r) (x y z : E) :
    (T.row a b r).zero x y z :=
  (T.row a b r).fill (T.radial ha hr x y) (T.radial ha hr y z) (T.radial ha hr z x)

theorem extend_cycle (R : TriangleRow E)
    (base : ∀ i j k, T.adj i j → R.zero i j k) (x y z : E) :
    R.zero x y z := by
  have aux : ∀ w, Along T.adj (fun _ => True) x w → R.zero x w z := by
    intro w hw
    induction hw with
    | start => exact R.turn (R.double z x)
    | @more u v _ h _ ih =>
      exact R.fill (R.swap (base u v x h |> R.turn |> R.turn)) (base u v z h) (R.turn ih)
  exact aux y (T.connected x y)

theorem vanishing (a b r x y z : E) : (T.row a b r).zero x y z := by
  apply T.extend_cycle
  intro i j k hij
  apply T.reflect
  apply T.extend_cycle
  intro u v w huv
  by_cases g : T.reg i j k
  · exact T.regular_row hij g u v w
  by_cases h : T.reg u v w
  · exact T.reflect (T.regular_row huv h i j k)
  exact T.corners hij g huv h

end RibbonTests

end ConwayThrackleFigureEightSystems
