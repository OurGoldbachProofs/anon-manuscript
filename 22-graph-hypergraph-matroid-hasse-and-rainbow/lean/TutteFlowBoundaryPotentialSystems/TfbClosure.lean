import TutteFlowBoundaryPotentialSystems.TfbExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type}

theorem closure_step {S : E → Prop} {C : Finset E → Prop}
    (all : ∀ e, TwoClosure S C e) (incomplete : ¬ ∀ e, S e) :
    ∃ c : Finset E, C c ∧ ∃ e d : E, e ∈ c ∧ ¬ S e ∧
      (∀ i ∈ c, i ≠ e → i ≠ d → S i) := by
  by_contra none
  apply incomplete
  intro e
  induction all e with
  | initial _ h => exact h
  | extend c hc x y hx _ ih =>
    by_contra nx
    exact none ⟨c,hc,x,y,hx,nx,ih⟩

theorem shift_two :
    ∀ x y a b : ZMod 3, ∃ t : ZMod 3,
      (a ≠ 0 → x+t*a ≠ 0) ∧ (b ≠ 0 → y+t*b ≠ 0) := by decide

variable [DecidableEq V] [Fintype E]

def TernaryCycle (G : Network V E) (c : Finset E) : Prop :=
  ∃ g : E → ZMod 3, boundary G g = 0 ∧ ∀ i, g i ≠ 0 ↔ i ∈ c

def Covers (G : Network V E) (S : E → Prop) : Prop :=
  ∃ f : E → ZMod 3, boundary G f = 0 ∧ ∀ e, ¬ S e → f e ≠ 0

theorem boundary_scale (G : Network V E) (g : E → ZMod 3) (t : ZMod 3) (x : V) :
    boundary G (fun i => t * g i) x = t * boundary G g x := by
  rw [boundary_apply, boundary_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem restore_two (G : Network V E) (S : E → Prop)
    (c : Finset E) (hc : TernaryCycle G c) (e d : E)
    (old : ∀ i ∈ c, i ≠ e → i ≠ d → S i)
    (h : Covers G (fun i => S i ∨ i ∈ c)) : Covers G S := by
  obtain ⟨f, hf, nz⟩ := h
  obtain ⟨g,hg,supp⟩ := hc
  obtain ⟨t,he,hd⟩ := shift_two (f e) (f d) (g e) (g d)
  let u : E → ZMod 3 := fun i => t * g i
  have hu : boundary G u = 0 := by
    funext x
    unfold u
    rw [boundary_scale, hg]
    exact mul_zero _
  refine ⟨f + u, by rw [boundary_add, hf, hu, add_zero], ?_⟩
  intro i hi
  change f i + t*g i ≠ 0
  by_cases hmem : i ∈ c
  · have gn := (supp i).mpr hmem
    by_cases ie : i = e
    · subst i
      exact he gn
    by_cases id : i = d
    · subst i
      exact hd gn
    exact False.elim (hi (old i hmem ie id))
  · have gz : g i = 0 := by
      by_contra ne
      exact hmem ((supp i).mp ne)
    rw [gz, mul_zero, add_zero]
    exact nz i (not_or.mpr ⟨hi, hmem⟩)

theorem ternary_completion (G : Network V E) (S : E → Prop)
    (all : ∀ e, TwoClosure S (TernaryCycle G) e) : Covers G S := by
  classical
  let missing (T : E → Prop) : Finset E := Finset.univ.filter fun i => ¬ T i
  suffices grow : ∀ n : ℕ, ∀ T : E → Prop, (missing T).card ≤ n →
      (∀ i, TwoClosure T (TernaryCycle G) i) → Covers G T from
    grow _ S (le_refl _) all
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T bound ht
    by_cases done : ∀ i, T i
    · refine ⟨0, ?_, fun i no => False.elim (no (done i))⟩
      funext v
      simp [boundary_apply]
    obtain ⟨c,hc,e,d,he,ne,old⟩ := closure_step ht done
    let U := fun i => T i ∨ i ∈ c
    have drop : missing U ⊂ missing T := by
      constructor
      · intro i hi
        simp [missing, U] at hi
        simp [missing, hi.1]
      · intro sub
        have hh := sub (show e ∈ missing T by simp [missing,ne])
        simp [missing,U,he] at hh
    have lt := lt_of_lt_of_le (Finset.card_lt_card drop) bound
    apply restore_two G T c hc e d old
    apply ih _ lt U (le_refl _)
    intro j
    induction ht j with
    | initial i hi => exact .initial i (Or.inl hi)
    | extend b hb x y hx _ step => exact .extend b hb x y hx step

theorem covered_six [Fintype V] (G : Network V E) (b : E → ZMod 2)
    (hb : boundary G b = 0)
    (gen : ∀ e, TwoClosure (fun i => b i ≠ 0) (TernaryCycle G) e) : IntegerFlow G 6 := by
  obtain ⟨f,hf,nz⟩ := ternary_completion G _ gen
  have hp := product_flow G b f hb hf (fun e => or_iff_not_imp_left.mpr (nz e))
  exact (tutte_equivalence (A := ZMod 2 × ZMod 3) (k := 6) G (by
    rw [Fintype.card_prod, ZMod.card, ZMod.card])).mp hp

theorem integer_mono (G : Network V E) {k m : ℕ} (le : k ≤ m)
    (h : IntegerFlow G k) : IntegerFlow G m := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, ?_, he⟩
  intro e
  obtain ⟨ne, a, b⟩ := hf e
  exact ⟨ne, by omega, by omega⟩

theorem covered_eight [Fintype V] (G : Network V E) (b : E → ZMod 2)
    (hb : boundary G b = 0)
    (gen : ∀ e, TwoClosure (fun i => b i ≠ 0) (TernaryCycle G) e) : IntegerFlow G 8 :=
  integer_mono G (by decide : 6 ≤ 8) (covered_six G b hb gen)

end Tfb
