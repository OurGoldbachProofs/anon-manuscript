import Char2Symplectic.OddGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 512

noncomputable section
namespace Char2Symplectic.Critical
open Matrix PosOneInThreeSat

variable {F K : Type} [Field F] [Field K] {m c : ℕ}

abbrev Port (c : ℕ) := Fin 3 × V c
abbrev Bad (w : F) := {a : F // ¬(a = 0 ∨ a = 1 ∨ a = w)}
abbrev Rows (w : F) (c : ℕ) :=
  (Bad w × Port c) ⊕ (Twelve × V c) ⊕ V c ⊕ (Fin 4 × Fin c)

def gates (w t : K) (x : Port c → K) : Matrix (Twelve × V c) (Twelve × V c) K :=
  blockDiagonal fun i => gate (1-w⁻¹) t (x (0,i)) (x (1,i)) (x (2,i))

def wires (φ : Formula m c) (x : Port c → K) : Matrix (V c) (V c) K :=
  diagonal fun i => x (0,i) + x (2,step φ i) - 1

def tests (x : Port c → K) : Matrix (Fin 4 × Fin c) (Fin 4 × Fin c) K :=
  blockDiagonal fun j => clause (x (1,0,j)) (x (1,1,j)) (x (1,2,j))

section
variable [DecidableEq F] [Fintype F]

def bans (ι : F →+* K) (w : F) (x : Port c → K) :
    Matrix (Bad w × Port c) (Bad w × Port c) K :=
  diagonal fun i => x i.2 - ι i.1.val

def pencil (φ : Formula m c) (ι : F →+* K) (w : F) (t : K) (x : Port c → K) :
    Matrix (Rows w c) (Rows w c) K :=
  fromBlocks (bans ι w x) 0 0 (fromBlocks (gates (ι w) t x) 0 0
    (fromBlocks (wires φ x) 0 0 (tests x)))

theorem bansGood (ι : F →+* K) (w : F) (x : Port c → F) :
    (bans ι w (ι ∘ x)).det ≠ 0 ↔ ∀ v, allowed w (x v) := by
  simp only [bans,det_diagonal,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,
    sub_ne_zero,Function.comp_apply,Ne,ι.injective.eq_iff]
  constructor
  · intro h v
    by_contra hf
    exact h (⟨x v,hf⟩,v) rfl
  · rintro h ⟨a,v⟩ eq
    exact a.property (eq ▸ h v)

end

theorem mapOneIff (ι : F →+* K) (z : F) : ι z = 1 ↔ z = 1 := by
  rw [← map_one ι,ι.injective.eq_iff]

theorem gatesGood (ι : F →+* K) {w : F} (hw : w ≠ 0) (hw' : w ≠ 1) (t : K)
    (x : Port c → F) (hx : ∀ v, allowed w (x v)) :
    (gates (ι w) t (ι ∘ x)).det ≠ 0 ↔
      ∀ i : V c, truth (x (0,i)) (x (1,i)) (x (2,i)) := by
  have h (v : Port c) : allowed (ι w) (ι (x v)) := by
    simpa [allowed,mapOneIff,ι.injective.eq_iff] using hx v
  simp only [gates,det_blockDiagonal,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,
    Function.comp_apply]
  apply forall_congr'
  intro i
  rw [gateTruth (by simpa using hw) (by simpa [mapOneIff] using hw') t (h _) (h _) (h _)]
  simp [truth,mapOneIff]

theorem wireBit (a b : Bool) : bit K a + bit K b - 1 ≠ 0 ↔ (a = b) := by
  cases a <;> cases b <;> simp [bit]

theorem truthBits (a b d : Bool) :
    truth (bit K a) (bit K b) (bit K d) ↔ a = b ∧ (d = true → b = true) := by
  cases a <;> cases b <;> cases d <;> simp [truth,bit]

theorem chooseBit [DecidableEq F] (x : Port c → F)
    (h : ∀ i : V c, truth (x (0,i)) (x (1,i)) (x (2,i))) :
    ∃ b : Port c → Bool, x = bit F ∘ b := by
  refine ⟨fun v => decide (x v = 1),?_⟩
  funext v
  obtain ⟨i,j⟩ := v
  have h' : x (i,j) = 0 ∨ x (i,j) = 1 := by
    specialize h j
    fin_cases i <;> simp only [truth] at h ⊢ <;> tauto
  rcases h' with he|he <;> simp [he,bit]

theorem testsGood (ι : F →+* K) (b : Port c → Bool) :
    (tests (ι ∘ (bit F ∘ b))).det ≠ 0 ↔ Valid (fun i => b (1,i)) := by
  have e : ι ∘ (bit F ∘ b) = bit K ∘ b := by ext; simp [bit]
  rw [e]
  simp [tests,det_blockDiagonal,Finset.prod_ne_zero_iff,clauseTruth,Valid]

theorem wiresGood (φ : Formula m c) (ι : F →+* K) (b : Port c → Bool) :
    (wires φ (ι ∘ (bit F ∘ b))).det ≠ 0 ↔ ∀ i, b (0,i) = b (2,step φ i) := by
  have e : ι ∘ (bit F ∘ b) = bit K ∘ b := by ext; simp [bit]
  rw [e]
  simp [wires,det_diagonal,Finset.prod_ne_zero_iff,wireBit]

theorem pencilGood [DecidableEq F] [Fintype F] (φ : Formula m c) (ι : F →+* K) {w : F} (hw : w ≠ 0) (hw' : w ≠ 1)
    (t : K) :
    (∃ x : Port c → F, (pencil φ ι w t (ι ∘ x)).det ≠ 0) ↔ Satisfiable φ := by
  simp only [pencil,det_fromBlocks_zero₂₁,mul_ne_zero_iff,bansGood]
  rw [← occurrences]
  constructor
  · rintro ⟨x,hx,hg,he,hc⟩
    rw [gatesGood ι hw hw' t x hx] at hg
    obtain ⟨b,rfl⟩ := chooseBit x hg
    rw [wiresGood] at he
    rw [testsGood] at hc
    simp only [Function.comp_apply,truthBits] at hg
    refine ⟨fun i => b (1,i),hc,fun i hi => (hg (step φ i)).2 ?_⟩
    rw [← he i,(hg i).1]
    exact hi
  · rintro ⟨b,hb,h⟩
    let d : Port c → Bool := fun v =>
      if v.1 = 2 then b ((step φ).symm v.2) else b v.2
    have hd : ∀ v : Port c, allowed w ((bit F ∘ d) v) := by
      intro v
      cases e : d v <;> simp [allowed,bit,e]
    refine ⟨bit F ∘ d,hd,(gatesGood ι hw hw' t _ hd).mpr ?_,(wiresGood φ ι d).mpr ?_,
      (testsGood ι d).mpr hb⟩
    · intro i
      simp only [Function.comp_apply,truthBits]
      refine ⟨rfl,?_⟩
      simpa [d] using h ((step φ).symm i)
    · intro i
      simp [d]

end Char2Symplectic.Critical
