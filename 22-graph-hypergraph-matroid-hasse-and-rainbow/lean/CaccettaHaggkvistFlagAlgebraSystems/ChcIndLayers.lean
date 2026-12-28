import CaccettaHaggkvistFlagAlgebraSystems.ChcIndDistance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} {A : V → V → Prop} {v x y z : V} {i j r : ℕ}

/-- No walk from x back to v of length at most i. -/
def Far (A : V → V → Prop) (v : V) (i : ℕ) (x : V) : Prop :=
  ∀ l, l ≤ i → ¬ Walk A x v l

theorem Far.mono (h : Far A v i x) (hji : j ≤ i) : Far A v j x :=
  fun l hl => h l (hl.trans hji)

theorem Far.step (h : Far A v i x) (e : A x y) (hj : j < i) : Far A v j y :=
  fun l hl p => h _ (by omega) (append (single e) p)

theorem Far.ne (h : Far A v i x) : x ≠ v := by
  intro e
  subst x
  exact h 0 (Nat.zero_le _) (stay A v)

theorem Far.exactly (h : Far A v i x) (e : A x y) (hn : ¬ Far A v i y) :
    Walk A y v i := by
  unfold Far at hn
  push Not at hn
  obtain ⟨l,hl,p⟩ := hn
  have he : l = i := by
    by_contra ne
    exact h _ (by omega) (append (single e) p)
  exact he ▸ p

theorem first_far (h : ¬ Short A r) (e : A v x) (hi : i+1 ≤ r) :
    Far A v i x := fun _ hl p => shorten h (p.snoc e) (by omega) (by omega)

theorem second_far (h : ¬ Short A r) (e : A v x) (e' : A x y) (hi : i+2 ≤ r) :
    Far A v i y := fun _ hl p => shorten h ((p.snoc e).snoc e') (by omega) (by omega)

variable [Fintype V]

noncomputable def region (A : V → V → Prop) (v : V) (i : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ¬ A v x ∧ Far A v i x)

@[simp] theorem mem_region : x ∈ region A v i ↔ ¬ A v x ∧ Far A v i x := by
  classical
  simp [region]

theorem region_mono (h : j ≤ i) : region A v i ⊆ region A v j := by
  intro u hu
  obtain ⟨hn,hf⟩ := mem_region.mp hu
  exact mem_region.mpr ⟨hn,hf.mono h⟩

theorem region_gap (h : x ∈ region A v i) (hp : 1 ≤ i) : CSS.gap A v x := by
  obtain ⟨hn,hf⟩ := mem_region.mp h
  exact ⟨hf.ne,hn,fun e => hf 1 hp (single e)⟩

theorem escape_layer (h : ¬ Short A r) (e : A v x)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hi : i+2 ≤ r) :
    ∃ w ∈ region A v i, A x w := by
  classical
  have hlt := (Finset.card_erase_lt_of_mem (mem_out.mpr e)).trans_le (hv x)
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ew := mem_out.mp hw
  have ne : w ≠ x := fun he =>
    shorten h (single (show A x x from he ▸ ew)) (by decide) (by omega)
  have nn : ¬ A v w := fun h' => hn (Finset.mem_erase.mpr ⟨ne,mem_out.mpr h'⟩)
  exact ⟨w,mem_region.mpr ⟨nn,second_far h e ew hi⟩,ew⟩

theorem sink_step (hx : x ∈ region A v i)
    (hs : ∀ y ∈ region A v i, ¬ A x y) (e : A x y) (hn : ¬ A v y) :
    Walk A y v i :=
  (mem_region.mp hx).2.exactly e fun hf => hs y (mem_region.mpr ⟨hn,hf⟩) e

theorem avoid_set (hv : ∀ z, (out A v).card ≤ (out A z).card)
    (e : A v x) (hn : ¬ A y x) : ∃ z, A y z ∧ ¬ A v z := by
  classical
  have hlt := (Finset.card_erase_lt_of_mem (mem_out.mpr e)).trans_le (hv y)
  obtain ⟨w,hw,hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ew := mem_out.mp hw
  have ne : w ≠ x := fun he => hn (he ▸ ew)
  exact ⟨w,ew,fun h' => hw' (Finset.mem_erase.mpr ⟨ne,mem_out.mpr h'⟩)⟩

end Hompe

end Chc
