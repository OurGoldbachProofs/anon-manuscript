import TwistCompatibility.Genus2.Family.Products

namespace TwistCompatibility.Genus2.Curves.SquareClass

def factors (E : Curve) (c : Chart) (w : Point) : List ℕ :=
  let s := scalar c.p (E.lead*c.d) ^^^ scalar c.p w.den
  E.roots.map fun a =>
    let r := w.num - w.den*a
    if r == 0 then 0 else s ^^^ scalar c.p r

def classAt (E : Curve) (c : Chart) (w : Point) (i : Fin E.roots.length) : ℕ :=
  if w.num - w.den * E.roots[i] = 0 then sumBits (factors E c w)
  else (scalar c.p (E.lead*c.d) ^^^ scalar c.p w.den) ^^^ scalar c.p (w.num - w.den*E.roots[i])

/-- Every root coordinate is included. A missing entry is filled by the sum
of the classes of all the nonzero factors. -/
theorem coordinates (E : Curve) (c : Chart) (w : Point) :
    classes E c.p c.d w = List.ofFn (classAt E c w) := by
  apply List.ext_getElem
  · simp [classes]
  · intro i hi hi'
    simp [classes,classAt,factors,Function.comp_def]
    split <;> simp_all

def Represents (K : Type) [Field K] (p : ℕ) (t : K) (z : ℕ) : Prop :=
  ∃ a : ℤ, a ≠ 0 ∧ Code p a z ∧ ∃ b : K, b ≠ 0 ∧ (a : K) = t * b^2

def Witness (K : Type) [Field K] (E : Curve) (c : Chart) (w : Point) : Prop :=
  OnCurve K E c.d w ∧
  classes E c.p c.d w = List.ofFn (classAt E c w) ∧
  ∀ i : Fin E.roots.length, w.num - w.den*E.roots[i] ≠ 0 →
    Represents K c.p ((E.lead : K)*c.d*(w.num/w.den-(E.roots[i] : K))) (classAt E c w i)

theorem witness {K : Type} [Field K] [CharZero K] {E : Curve} {c : Chart}
    (hp : c.p = 0 ∨ c.p.Prime) (hr : readable E c = true)
    {w : Point} (hw : w ∈ c.pts) (h : OnCurve K E c.d w) : Witness K E c w := by
  have hc := List.all_eq_true.mp hr w hw
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hc
  refine ⟨h,coordinates _ _ _,?_⟩
  intro i hi
  have hb := (h5 E.roots[i] (List.getElem_mem i.isLt)).resolve_left hi
  have ht := code_mul hp h1 h2 (scalar_code hp _ h3) (scalar_code hp _ h4)
  have hn := mul_ne_zero h1 h2
  have hz := code_mul hp hn hi ht (scalar_code hp _ hb)
  have hd : (w.den : K) ≠ 0 := by exact_mod_cast h2
  rw [classAt,ite_eq_right hi]
  refine ⟨_,mul_ne_zero hn hi,hz,w.den,hd,?_⟩
  push_cast
  field_simp

def KummerTable (E : Curve) (l : List Chart) : Prop :=
  ∀ c ∈ l, LocalBasis E c ∧
    ((c.p = 0 ∧ ∀ w ∈ c.pts, Witness ℝ E c w) ∨
    ∃ hp : c.p.Prime, letI : Fact c.p.Prime := ⟨hp⟩
                      ∀ w ∈ c.pts, Witness ℚ_[c.p] E c w)

theorem kummer {E : Curve} {l : List Chart}
    (h : ∀ c ∈ l, LocalBasis E c) (hr : l.all (readable E) = true) :
    KummerTable E l := by
  intro c hc
  have hb := h c hc
  refine ⟨hb,?_⟩
  have he := List.all_eq_true.mp hr c hc
  rcases hb.1 with ⟨hp,hw⟩ | ⟨hp,hw⟩
  · exact .inl ⟨hp,fun w h => witness (.inl hp) he h (hw w h)⟩
  · refine .inr ⟨hp,?_⟩
    have : Fact c.p.Prime := ⟨hp⟩
    exact fun w h => witness (.inr hp) he h (hw w h)

theorem all_tables :
    KummerTable CurveH.model CurveH.charts ∧ KummerTable CurveG.model CurveG.charts ∧
    KummerTable CurveD.model CurveD.charts ∧ KummerTable CurveF.model CurveF.charts :=
  ⟨kummer CurveH.descent.localBases all_readable.1,
    kummer CurveG.descent.localBases all_readable.2.1,
    kummer CurveD.descent.localBases all_readable.2.2.1,
    kummer CurveF.descent.localBases all_readable.2.2.2⟩

end TwistCompatibility.Genus2.Curves.SquareClass
