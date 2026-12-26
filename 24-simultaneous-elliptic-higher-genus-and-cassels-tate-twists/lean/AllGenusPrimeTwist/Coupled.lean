import AllGenusPrimeTwist.ScalarGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Independent binary pencils with a common, possibly non-product, isotropic boundary. -/
namespace AllGenusPrimeTwist.Coupled
open AllGenusPrimeTwist.Graph
abbrev F := ZMod 2
variable {I : Type} {k : I → ℕ}

def solves {m : ℕ} (D : Data F m) (z : Fin m → F) (v : Fin m → V F) : Prop :=
  ∀ i, D.Satisfies i (z i) v

theorem output {m : ℕ} (D : Data F m) (z : Fin m → F) (v w : Fin m → V F)
    (hv : solves D z v) (hw : solves D z w) :
    pair (row D.e v) (row D.e w) = 0 := by
  rw [← D.totalPair]
  apply Finset.sum_eq_zero
  intro i _
  unfold Data.contribution
  rw [show D.C i (row (D.W i) v) = _ from hv i,
      show D.C i (row (D.W i) w) = _ from hw i]
  exact samePair _ _ _ _ _

theorem perpendicular (v w : V F) (hn : w ≠ 0) (h : pair v w = 0) :
    ∃ c : F, v = c • w := by
  have aux : ∀ a b x y : F, (x ≠ 0 ∨ y ≠ 0) → a*y + b*x = 0 →
      ∃ c : F, a = c*x ∧ b = c*y := by decide
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hz
    apply hn
    ext i
    fin_cases i <;> simp [hz]
  obtain ⟨c, ha, hb⟩ := aux _ _ _ _ hw h
  exact ⟨c, by ext i; fin_cases i <;> simp [ha, hb]⟩

theorem avoid {m : ℕ} (D : Data F m) (P : (Fin m → V F) → Prop)
    (hi : ∀ v w, P v → P w → pair (row D.e v) (row D.e w) = 0) :
    ∃ z, ∀ v, P v → solves D z v → v = 0 := by
  have hex : ∃ a : V F, ∀ v, P v → ∃ c : F, row D.e v = c • a := by
    by_cases ht : ∃ w, P w ∧ row D.e w ≠ 0
    · obtain ⟨w, hw, hn⟩ := ht
      exact ⟨row D.e w, fun v hv => perpendicular _ _ hn (hi v w hv hw)⟩
    push Not at ht
    exact ⟨0, fun v hv => ⟨0, by rw [ht v hv, zero_smul]⟩⟩
  obtain ⟨a, ha⟩ := hex
  obtain ⟨z, hz⟩ := Frequency.universalBinary_closed m { D with line := a }
  exact ⟨z, fun v hv hs => hz v (ha v hv) hs⟩

abbrev State (k : I → ℕ) := ∀ i, Fin (k i) → V F
abbrev Labels (k : I → ℕ) := ∀ i, Fin (k i) → F

def allowed (D : ∀ i, Data F (k i)) (L : Set (I → V F)) (v : State k) : Prop :=
  (fun i => row (D i).e (v i)) ∈ L

def active (D : ∀ i, Data F (k i)) (S : Finset I) (z : Labels k) (v : State k) : Prop :=
  ∀ i, i ∈ S → solves (D i) (z i) (v i)

def isotropic [Fintype I] (L : Set (I → V F)) : Prop :=
  ∀ u ∈ L, ∀ w ∈ L, ∑ i, pair (u i) (w i) = 0

theorem off_zero (D : ∀ i, Data F (k i)) (S : Finset I) (z : Labels k) (v : State k)
    (hs : ∀ j, j ∉ S → v j = 0) (j : I) (hj : j ∉ S) :
    solves (D j) (z j) (v j) := by
  rw [hs j hj]
  intro i
  simp [Data.Satisfies, row]

theorem choose [Fintype I] [DecidableEq I] (D : ∀ i, Data F (k i)) (L : Set (I → V F)) (hL : isotropic L) :
    ∃ z : Labels k, ∀ v : State k, allowed D L v →
      (∀ i, solves (D i) (z i) (v i)) → v = 0 := by
  have step (S : Finset I) : ∃ z : Labels k, ∀ v : State k, allowed D L v →
      (∀ j, j ∉ S → v j = 0) → active D S z v → v = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun v _ hs _ => funext fun j => hs j (by simp)⟩
    | @insert i S hi ih =>
      obtain ⟨z, hz⟩ := ih
      let P := fun u => ∃ v : State k, allowed D L v ∧
        (∀ j, j ∉ insert i S → v j = 0) ∧ active D S z v ∧ v i = u
      have hp : ∀ a b, P a → P b → pair (row (D i).e a) (row (D i).e b) = 0 := by
        rintro _ _ ⟨v, hv, hvs, hva, rfl⟩ ⟨w, hw, hws, hwa, rfl⟩
        have h := hL _ hv _ hw
        rw [Finset.sum_eq_single i] at h
        · exact h
        · intro j _ hji
          by_cases hj : j ∈ S
          · exact output _ _ _ _ (hva j hj) (hwa j hj)
          have ho : j ∉ insert i S := by simp [hji, hj]
          exact output _ _ _ _ (off_zero D _ z v hvs j ho) (off_zero D _ z w hws j ho)
        · simp
      obtain ⟨b, hb⟩ := avoid (D i) P hp
      refine ⟨Function.update z i b, fun v hv hs ha => ?_⟩
      have hS : active D S z v := by
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simpa [Function.update_of_ne hji] using ha j (Finset.mem_insert_of_mem hj)
      have hzero : v i = 0 := hb _ ⟨v, hv, hs, hS, rfl⟩ (by simpa using ha i (by simp))
      refine hz v hv (fun j hj => ?_) hS
      by_cases he : j = i
      · exact he.symm ▸ hzero
      exact hs j (by simp [he, hj])
  obtain ⟨z, hz⟩ := step Finset.univ
  exact ⟨z, fun v hv ha => hz v hv (by simp) (fun i _ => ha i)⟩

end AllGenusPrimeTwist.Coupled
