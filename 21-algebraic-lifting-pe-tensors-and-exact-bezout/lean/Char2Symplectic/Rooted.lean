import Char2Symplectic.PortProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff
variable {ι : Type*} {R E F : Set ι → Prop} {p : ι} {Y : Set ι}

/-- A local test in the interval from a singleton to the requested tuple.
The direction of the exchange may depend on the singleton. -/
def Shield (R : Set ι → Prop) (Y : Set ι) : Prop :=
  ∀ a ∈ Y, (R {a} ∧ ({a} : Set ι) ⊂ Y) ∨
    ∃ i ∈ ({a} : Set ι) ∆ Y, ∃ A : Set ι, (A = {a} ∨ A = Y) ∧
      ∀ j ∈ ({a} : Set ι) ∆ Y, R (A ∆ {i,j}) ∧ (A ∆ {i,j}) ⊂ Y

/-- The context has a separate root port. -/
def Rooted (F : Set ι → Prop) (p : ι) (Y : Set ι) :=
  p ∉ Y ∧ F (insert p Y)

theorem root_entry (hx : ExchangeLaw F) (hz : F ∅) (ht : Rooted F p Y) :
    F {p} ∨ ∃ a ∈ Y, F (insert p {a}) := by
  obtain ⟨a,ha,hpa⟩ := hx hz ht.2 p (by simp [Set.mem_symmDiff])
  rw [show (∅ : Set ι) ∆ insert p Y = insert p Y from bot_symmDiff _] at ha
  rw [show (∅ : Set ι) ∆ {p,a} = {p,a} from bot_symmDiff _] at hpa
  rw [Set.mem_insert_iff] at ha
  rcases ha with rfl|ha
  · left
    simpa using hpa
  exact .inr ⟨a,ha,hpa⟩

theorem rooted_exchange (hx : ExchangeLaw F) : ExchangeLaw (Rooted F p) := by
  intro A B ha hb i hi
  have eq : (insert p A : Set ι) ∆ insert p B = A ∆ B := by
    have h₁ := ha.1
    have h₂ := hb.1
    ext z
    simp only [Set.mem_symmDiff, Set.mem_insert_iff]
    grind
  obtain ⟨j,hj,hf⟩ := hx ha.2 hb.2 i (eq.symm ▸ hi)
  rw [eq] at hj
  have ne (z : ι) (h : z ∈ A ∆ B) : p ≠ z := by
    rintro rfl
    simp [Set.mem_symmDiff, ha.1,hb.1] at h
  refine ⟨j,hj,?_,?_⟩
  · simp [Set.mem_symmDiff, ha.1, ne i hi, ne j hj]
  have h₁ := ne i hi
  have h₂ := ne j hj
  rw [show insert p (A ∆ {i,j}) = (insert p A : Set ι) ∆ {i,j} by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_symmDiff]
    grind]
  exact hf

theorem shortcut (h : Shield R Y) (hx : ExchangeLaw F) (hz : F ∅)
    (hr : R ∅) (ht : Rooted F p Y) (hne : Y ≠ ∅) :
    ∃ Z, Z ⊂ Y ∧ R Z ∧ Rooted F p Z := by
  rcases root_entry hx hz ht with hp|⟨a,ha,hpa⟩
  · exact ⟨∅,Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr hne),hr,
      by simp [Rooted, hp]⟩
  have hs : Rooted F p {a} :=
    ⟨by rintro (rfl : p = a); exact ht.1 ha,hpa⟩
  rcases h a ha with ⟨hr',lt⟩|⟨i,hi,A,hA,hmove⟩
  · exact ⟨{a},lt,hr',hs⟩
  have step : ∃ j ∈ ({a} : Set ι) ∆ Y, Rooted F p (A ∆ {i,j}) := by
    rcases hA with rfl|rfl
    · exact rooted_exchange hx hs ht i hi
    rw [symmDiff_comm] at hi ⊢
    exact rooted_exchange hx ht hs i hi
  obtain ⟨j,hj,hj'⟩ := step
  exact ⟨_,(hmove j hj).2,(hmove j hj).1,hj'⟩

/-- The parity condition on a port set is a separate predicate here. -/
def Agreement (R E : Set ι → Prop) (even : Set ι → Prop) :=
  R ∅ ∧ E ∅ ∧ (∀ X, E X → even X) ∧
    ∀ X, even X → ¬(R X ↔ E X) → Shield R X

theorem restore {even : Set ι → Prop} (h : Agreement R E even)
    (hx : ExchangeLaw F) (hz : F ∅) (hy : E Y) (ht : Rooted F p Y) :
    ∃ Z, Z ⊆ Y ∧ R Z ∧ Rooted F p Z := by
  by_cases hr : R Y
  · exact ⟨Y,Set.Subset.rfl,hr,ht⟩
  have hn : Y ≠ ∅ := fun he => hr (he.symm ▸ h.1)
  have hs := h.2.2.2 Y (h.2.2.1 Y hy) (fun he => hr (he.mpr hy))
  obtain ⟨Z,hz',hr',ht'⟩ := shortcut hs hx hz h.1 ht hn
  exact ⟨Z,hz'.1,hr',ht'⟩

theorem minimal_transfer {even : Set ι → Prop} (h : Agreement R E even)
    (hx : ExchangeLaw F) (hz : F ∅) (hy : R Y) (ht : Rooted F p Y)
    (hm : ∀ Z, Z ⊂ Y → R Z → ¬ Rooted F p Z) (he : even Y) : E Y := by
  by_contra hf
  have hn : Y ≠ ∅ := fun h' => hf (h'.symm ▸ h.2.1)
  have hs := h.2.2.2 Y he (fun e => hf (e.mp hy))
  obtain ⟨Z,hz',hr',ht'⟩ := shortcut hs hx hz h.1 ht hn
  exact hm Z hz' hr' ht'

end Char2Symplectic.Hermitian
