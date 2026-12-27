import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem levelDegree {E : CurveDatum} {r d : ℕ} {L : Ground}
    (h : CommonLevel E r L) (hd : degree E.base ≤ d) (hr : r ≤ 60) :
    degree L ≤ d * 40924800 := by
  apply h.2.trans
  calc
    _ ≤ d * 60 * ((29 ^ 2 - 1) * (29 ^ 2 - 29)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hr)
    _ = _ := by ring

theorem uniformCap (A : ℕ → ℕ → SiegelModel) (br : Brunebarbe A)
    (av : Family383AV (A 2 29)) (tower : CyclotomicTower) (D : ℕ) :
    ∃ b, PointCap (A 2 29) D b := by
  have h := av (br 2 29 (by decide) (by decide))
  choose b hb using fun e : ℕ => h (e + 1) (by omega)
  refine ⟨(Finset.range (D + 1)).sup b, ?_⟩
  intro L hL hd T ht
  obtain ⟨e, he, hed⟩ := tower L hL
  cases e with
  | zero => omega
  | succ n =>
    exact (hb n L hL hed T ht).trans
      (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega)))

theorem allClosedPieces (A : ℕ → ℕ → SiegelModel) (br : Brunebarbe A)
    (av : Family383AV (A 2 29)) (tower : CyclotomicTower) (D : ℕ) :
    ∃ b, ∀ L : Ground, HasLevelRoot L → degree L ≤ D →
      ∀ Z : Set (A 2 29).point, ∀ T : Finset (A 2 29).point,
        (∀ x ∈ T, x ∈ (A 2 29).rational L ∩ Z) → T.card ≤ b := by
  obtain ⟨b, hb⟩ := uniformCap A br av tower D
  exact ⟨b, fun L hl hd _ T hT => hb L hl hd T fun x hx => (hT x hx).1⟩

end SerreUniformitySiegelAndNonSplitCartan
