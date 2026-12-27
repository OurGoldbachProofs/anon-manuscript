import Mathlib
import DiagonalRamseyBookDescent.DrbWallCrossing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- One support test. The weight κ may be any admissible majorant of the
normalized stopping surplus, including zero. -/
def wallTest (f F D : ℝ → ℝ) (s t μ κ : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 ∧ F t - t * (-Real.log μ) ≤ κ * (-Real.log (1 - μ)) ∧
  F s ≤ s * f ((1 - κ) / s) + κ * ((-Real.log (wallCut (D s))) / (1 - μ))

theorem wallSupportCost {f : ℝ → ℝ} {p w μ A B s κ : ℝ}
    (adm : wallAdmissible f p w μ A B) (hs : 0 < s) (hk : κ ≤ 1) :
    s * f ((1 - κ) / s) ≤ (1 - κ) * A + s * B := by
  obtain ⟨δ, hδ, h⟩ := adm.2.2.2.2.2.2.2.2
  have ht := div_nonneg (sub_nonneg.mpr hk) hs.le
  have hl : f ((1 - κ) / s) ≤ A * ((1 - κ) / s) + B := by
    linarith only [h _ ht, hδ, mul_nonneg hδ.le ht]
  apply (mul_le_mul_of_nonneg_left hl hs.le).trans
  field_simp
  exact le_of_eq (by ring)

theorem wallUseTest {f F D : ℝ → ℝ} {p w μ A B s t κ : ℝ} (hs : 0 < s)
    (hp : p ≤ wallCut (D s)) (adm : wallAdmissible f p w μ A B)
    (test : wallTest f F D s t μ κ) :
    F s + w * F t ≤ A + s * B + w * t * (-Real.log μ) := by
  obtain ⟨hk, hk1, he, hf⟩ := test
  have hr := wallSupportCost adm hs hk1
  obtain ⟨hp0, _, hw, _, hμ, _, _, hA, _⟩ := adm
  have hc := div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp0 hp))
    (sub_nonneg.mpr hμ.le)
  have hz := mul_le_mul_of_nonneg_left (le_trans
    (add_le_add_right hc (w * (-Real.log (1 - μ)))) hA.le) hk
  linarith only [hf, hr, hz, mul_le_mul_of_nonneg_left he hw.le]

def wallPiecewise (F D : ℝ → ℝ) (V : Finset ℝ) : Prop :=
  F 0 = 0 ∧ 0 ∈ V ∧ ∀ x, 0 < x → x ≤ 1 →
  ∃ a ∈ V, ∃ b ∈ V, 0 ≤ a ∧ a < x ∧ x ≤ b ∧ b ≤ 1 ∧
    (∀ v ∈ V, x ≤ v → b ≤ v) ∧
    wallCut (D x) ≤ wallCut (D a) ∧ wallCut (D x) ≤ wallCut (D b) ∧
    ∃ d : ℝ, ∀ y ∈ Set.Icc a b, F y = F a + d * (y - a)

theorem wallAffineMaximum {a b x : ℝ} (hx : a ≤ x) (hy : x ≤ b)
    (e : ℝ → ℝ) (r : ℝ) (ha : e a ≤ 0) (hb : e b ≤ 0)
    (hl : ∀ y ∈ Set.Icc a b, e y = e a + r * (y - a)) : e x ≤ 0 := by
  rw [hl x ⟨hx, hy⟩]
  rcases le_total r 0 with hr | hr
  · exact add_nonpos ha (mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr hx))
  · rw [hl b ⟨hx.trans hy, le_rfl⟩] at hb
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (show x - a ≤ b - a by linarith) hr) _) hb

def wallVertexTests (f F D : ℝ → ℝ) (V : Finset ℝ) : Prop :=
  ∀ s ∈ V, 0 < s → s ≤ 1 → ∀ μ, 0 < μ → μ < 1 →
    ∀ t ∈ V, 0 ≤ t → t ≤ s → ∃ κ, wallTest f F D s t μ κ

noncomputable def wallDefect (F : ℝ → ℝ) (w μ A B s t : ℝ) : ℝ :=
  F s + w * F t - (A + s * B + w * t * (-Real.log μ))

theorem wallInterpolateStop {F : ℝ → ℝ} {w μ A B s t a b d : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) (hd : ∀ y ∈ Set.Icc a b, F y = F a + d * (y - a))
    (ha : wallDefect F w μ A B s a ≤ 0) (hb : wallDefect F w μ A B s b ≤ 0) :
    wallDefect F w μ A B s t ≤ 0 := by
  apply wallAffineMaximum hat htb (wallDefect F w μ A B s) (w * (d + Real.log μ)) ha hb
  intro y hy
  unfold wallDefect
  rw [hd y hy]
  ring

theorem wallInterpolateVertex {f F D : ℝ → ℝ} {V : Finset ℝ}
    (hpw : wallPiecewise F D V) (htest : wallVertexTests f F D V)
    {s t p w μ A B : ℝ} (hsV : s ∈ V) (ht0 : 0 ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hp : p ≤ wallCut (D s)) (adm : wallAdmissible f p w μ A B) :
    wallDefect F w μ A B s t ≤ 0 := by
  rcases eq_or_lt_of_le (ht0.trans hts) with h0 | hs0
  · have h : t = 0 := by linarith
    have hA := adm.2.2.2.2.2.1
    simp [wallDefect, ← h0, h, hpw.1, hA.le]
  have hμ := adm.2.2.2.1
  have hμ1 := adm.2.2.2.2.1
  have vert : ∀ v ∈ V, 0 ≤ v → v ≤ s → wallDefect F w μ A B s v ≤ 0 := by
    intro v hv hv0 hvs
    obtain ⟨_, hκ⟩ := htest s hsV hs0 hs1 μ hμ hμ1 v hv hv0 hvs
    exact sub_nonpos.mpr (wallUseTest hs0 hp adm hκ)
  rcases eq_or_lt_of_le ht0 with h0 | ht
  · rw [← h0]
    exact vert 0 hpw.2.1 le_rfl hs0.le
  · obtain ⟨a, ha, b, hb, ha0, hat, htb, _, hmin, _, _, d, hd⟩ := hpw.2.2 t ht (hts.trans hs1)
    exact wallInterpolateStop hat.le htb hd (vert a ha ha0 (hat.le.trans hts))
      (vert b hb (ht0.trans htb) (hmin s hsV hts))

theorem wallPolygonTerminal {f F D : ℝ → ℝ} {V : Finset ℝ}
    (hpw : wallPiecewise F D V) (htest : wallVertexTests f F D V) :
    wallTerminal f F D := by
  intro s t p w μ A B ht0 hts hs1 hp adm
  obtain ⟨a, ha, b, hb, ha0, has, hsb, hb1, _, hca, hcb, d, hd⟩ :=
    hpw.2.2 s (ht0.trans_le hts) hs1
  have hl := fun {s t} => wallInterpolateVertex (s := s) (t := t) hpw htest (p := p) (w := w) (μ := μ) (A := A) (B := B)
  have va := fun {y} hy ya => hl ha (s := a) (t := y) hy ya (has.le.trans hs1) (hp.trans hca) adm
  have vb := fun {y} hy yb => hl hb (s := b) (t := y) hy yb hb1 (hp.trans hcb) adm
  have fixed : ∀ y, 0 ≤ y → y ≤ a → wallDefect F w μ A B s y ≤ 0 := by
    intro y hy0 hya
    apply wallAffineMaximum has.le hsb (fun u => wallDefect F w μ A B u y) (d - B)
      (va hy0 hya) (vb hy0 (hya.trans (has.le.trans hsb)))
    intro x hx
    unfold wallDefect
    rw [hd x hx]
    ring
  apply sub_nonpos.mp
  change wallDefect F w μ A B s t ≤ 0
  rcases le_total t a with h | h
  · exact fixed t ht0.le h
  · have diag : wallDefect F w μ A B s s ≤ 0 := by
      apply wallAffineMaximum has.le hsb (fun u => wallDefect F w μ A B u u)
        (d + w * d - B + w * Real.log μ) (va ha0 le_rfl)
          (vb (ha0.trans (has.le.trans hsb)) le_rfl)
      intro x hx
      unfold wallDefect
      rw [hd x hx]
      ring
    exact wallInterpolateStop (d := d) h hts
      (fun x hx => hd x ⟨hx.1, hx.2.trans hsb⟩) (fixed a ha0 le_rfl) diag

theorem wallPolygonCriterion {f F D : ℝ → ℝ} {V : Finset ℝ}
    (hs : wallSupport F D) (hpw : wallPiecewise F D V)
    (htest : wallVertexTests f F D V) (hd : Real.log 2 ≤ D 1) :
    ENNReal.ofReal (F 1) ≤ ⨅ n, wallDepth f n (1/2) 1 :=
  wallDiagonalComparison hs (wallPolygonTerminal hpw htest) hd

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallSupportCost
#print axioms DiagonalRamseyBookDescent.wallUseTest
#print axioms DiagonalRamseyBookDescent.wallAffineMaximum
#print axioms DiagonalRamseyBookDescent.wallInterpolateStop
#print axioms DiagonalRamseyBookDescent.wallInterpolateVertex
#print axioms DiagonalRamseyBookDescent.wallPolygonTerminal
#print axioms DiagonalRamseyBookDescent.wallPolygonCriterion
