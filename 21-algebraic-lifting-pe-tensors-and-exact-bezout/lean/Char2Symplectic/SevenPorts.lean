import Char2Symplectic.Anchor
import Char2Symplectic.SixPorts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian.Seven
open scoped symmDiff

def ports (x : ℕ) : Set (Fin 7) := {i | x.testBit i.val}
def diff (x y : ℕ) (i : Fin 7) := x.testBit i.val ≠ y.testBit i.val
def flip (x : ℕ) (i j : Fin 7) : ℕ := x ^^^ ((2^i.val) ||| (2^j.val))

theorem atDiff (x y : ℕ) (i : Fin 7) : i ∈ ports x ∆ ports y ↔ diff x y i := by
  simp only [Set.mem_symmDiff,ports,Set.mem_ofPred_eq,diff]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

theorem atFlip (x : ℕ) (i j : Fin 7) : ports (flip x i j) = ports x ∆ {i,j} := by
  ext a
  simp only [flip,ports,Set.mem_ofPred_eq,Set.mem_symmDiff,Set.mem_insert_iff,
    Set.mem_singleton_iff,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,
    Fin.val_inj]
  cases x.testBit a.val <;> by_cases h : i = a <;> by_cases g : j = a <;>
    simp [h,g,eq_comm (a := a)]

variable {E R : Set (Fin 7) → Prop}

theorem missing {x y : ℕ} (i : Fin 7) (bad : List ℕ) (law : EvenMoves E)
    (hy : E (ports y)) (hi : diff x y i)
    (hc : ∀ j : Fin 7, diff x y j → i ≠ j → flip x i j ∈ bad)
    (no : ∀ u ∈ bad, ¬E (ports u)) : ¬E (ports x) := by
  intro hx
  obtain ⟨j,hj,hn,h⟩ := law hx hy i ((atDiff ..).mpr hi)
  rw [← atFlip] at h
  exact no _ (hc j ((atDiff ..).mp hj) hn) h

theorem evenConflict (law : EvenMoves E)
    (a : E (ports 0)) (b : E (ports 18)) (c : E (ports 125))
    (n₁ : ¬E (ports 20)) (n₂ : ¬E (ports 24)) (n₃ : ¬E (ports 48))
    (n₄ : ¬E (ports 63)) (n₅ : ¬E (ports 126)) : False := by
  have no₀ : ¬E (ports 60) := by
    intro ht
    exact missing 4 [20,24,48] law ht (by unfold diff; decide)
      (by unfold diff; decide) (by simp [n₁,n₂,n₃]) a
  have step (x : ℕ) (i : Fin 7) (hi : diff x 125 i)
      (h : ∀ j : Fin 7, diff x 125 j → i ≠ j → flip x i j ∈ [60,63,126]) :
      ¬E (ports x) :=
    missing i _ law c hi h (by simp [no₀,n₄,n₅])
  have d₁ := step 30 5 (by unfold diff; decide) (by unfold diff; decide)
  have d₂ := step 54 3 (by unfold diff; decide) (by unfold diff; decide)
  have d₃ := step 58 2 (by unfold diff; decide) (by unfold diff; decide)
  have f₁ : ¬E (ports 92) := missing 6 [20,24,30] law b
    (by unfold diff; decide) (by unfold diff; decide) (by simp [n₁,n₂,d₁])
  have f₂ : ¬E (ports 116) := missing 6 [20,48,54] law b
    (by unfold diff; decide) (by unfold diff; decide) (by simp [n₁,n₃,d₂])
  have f₃ : ¬E (ports 120) := missing 6 [24,48,58] law b
    (by unfold diff; decide) (by unfold diff; decide) (by simp [n₂,n₃,d₃])
  exact missing 0 [60,92,116,120,126] law b (by unfold diff; decide)
    (by unfold diff; decide) (by simp [no₀,f₁,f₂,f₃,n₅]) c

def family (l : List ℕ) (X : Set (Fin 7)) := ∃ x ∈ l, ports x = X
def checks (l : List ℕ) :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ i : Fin 7, diff x y i →
    ∃ j : Fin 7, diff x y j ∧ flip x i j ∈ l

theorem exchange {l : List ℕ} (ok : checks l) : ExchangeLaw (family l) := by
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ i hi
  obtain ⟨j,hj,h⟩ := ok x hx y hy i ((atDiff ..).mp hi)
  exact ⟨j,(atDiff ..).mpr hj,_,h,atFlip x i j⟩

theorem one : ports 16 = {4} := by
  ext i
  fin_cases i <;> simp [ports] <;> decide

theorem empty : ports 0 = ∅ := by ext i; simp [ports]

theorem hit {l : List ℕ} (hl : 16 ∈ l) : family l {4} := ⟨16,hl,one⟩

theorem necessary {y : ℕ} (l : List ℕ) (ok : checks l)
    (inl : 16 ∈ l) (yl : y ∈ l)
    (small : ∀ x ∈ l, ∀ i : Fin 7, x.testBit i.val = true → y.testBit i.val = true)
    (no : ∀ x ∈ l, R (ports x) → x = y) : Mandatory R (ports y) := by
  right
  refine ⟨family l,exchange ok,⟨_,yl,rfl⟩,⟨4,?_,hit inl⟩,?_,?_⟩
  · exact small 16 inl 4 (by decide)
  · rintro _ ⟨x,hx,rfl⟩ i hi
    exact small x hx i hi
  rintro _ ⟨x,hx,rfl⟩ hr
  rw [no x hx hr]

theorem forbidden {even : Set (Fin 7) → Prop} (anc : Anchored R E 4 even)
    {y : ℕ} (l : List ℕ) (ok : checks l) (inl : 16 ∈ l) (yl : y ∈ l)
    (hy : 4 ∈ ports y) (no : ∀ x ∈ l, ¬R (ports x)) : ¬E (ports y) := by
  intro he
  have never : ∀ Z, family l Z → ¬R Z := by rintro _ ⟨x,hx,rfl⟩; exact no x hx
  have hx := exchange ok
  have ht : family l (ports y) := ⟨_,yl,rfl⟩
  have hs := hit inl
  rcases anc.2.2.2 _ he (no y yl) with h|h
  · rcases h 4 hy with h'|⟨i,hi,A,hA,hmove⟩
    · exact never _ hs h'.1
    have step : ∃ j ∈ ({4} : Set (Fin 7)) ∆ ports y, family l (A ∆ {i,j}) := by
      rcases hA with rfl|rfl
      · exact hx hs ht i hi
      rw [symmDiff_comm] at hi ⊢
      exact hx ht hs i hi
    obtain ⟨j,hj,hz⟩ := step
    exact never _ hz (hmove j hj).1
  obtain ⟨Z,hr,hz⟩ := h _ hx hs ht
  exact never _ hz hr

/-- Only these tests of the slice with the fifth port present are used.
Changing all the other entries at once is allowed. -/
def slice (R : Set (Fin 7) → Prop) : Prop :=
  R (ports 18) ∧ R (ports 125) ∧
  ∀ u ∈ [16,19,20,23,24,28,48,52,56,59,60,63,81,82,93,94,114,117,121,126], ¬ R (ports u)

theorem enlarge {S : Set (Fin 7) → Prop} (h : slice R)
    (keep : ∀ X, R X → S X) (extra : ∀ X, S X → ¬ R X → 4 ∉ X) : slice S := by
  refine ⟨keep _ h.1,keep _ h.2.1,?_⟩
  have inc : ∀ x ∈ [16,19,20,23,24,28,48,52,56,59,60,63,81,82,93,94,114,117,121,126], x.testBit 4 = true := by decide
  intro u hu hs
  exact extra _ hs (h.2.2 _ hu) (inc u hu)

set_option maxHeartbeats 2200000 in
theorem singleAnchorWall {even : Set (Fin 7) → Prop}
    (s : slice R) (e : EvenMoves E)
    (e₁ : even (ports 18)) (e₂ : even (ports 125)) (anc : Anchored R E 4 even) : False := by
  have no := s.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at no
  refine evenConflict e (empty.symm ▸ anc.2.1) (anc.2.2.1 _ s.1 e₁ ?_)
    (anc.2.2.1 _ s.2.1 e₂ ?_) ?_ ?_ ?_ ?_ ?_
  · apply necessary [16,18] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by decide +kernel)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply necessary [16,28,52,56,60,81,93,117,121,125] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by decide +kernel)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply forbidden anc [16,20] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by change Nat.testBit 20 4 = true; decide)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply forbidden anc [16,24] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by change Nat.testBit 24 4 = true; decide)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply forbidden anc [16,48] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by change Nat.testBit 48 4 = true; decide)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply forbidden anc [16,19,20,23,56,59,60,63] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by change Nat.testBit 63 4 = true; decide)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind
  · apply forbidden anc [16,28,48,60,82,94,114,126] (by unfold checks diff; decide +kernel)
      (by decide) (by decide) (by change Nat.testBit 126 4 = true; decide)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind

end Char2Symplectic.Hermitian.Seven
