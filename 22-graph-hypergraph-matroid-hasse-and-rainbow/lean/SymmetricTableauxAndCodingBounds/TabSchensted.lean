module
public import SymmetricTableauxAndCodingBounds.TabTrail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {A : ℕ → ℕ → ℕ} {m n i j k : ℕ}

def layerRow (A : ℕ → ℕ → ℕ) (l i j : ℕ) := grid A i j l

def source (A : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => A
  | l+1 => shadow (layerRow A l)

lemma layer_rule (A : ℕ → ℕ → ℕ) (l : ℕ) : Layer (source A l) (layerRow A l) := by
  constructor
  · intro j
    simp [layerRow]
  · intro i
    simp [layerRow]
  · intro i j
    unfold layerRow
    rw [grid_step]
    cases l <;> rfl

lemma source_sparse (s : Sparse A) (l : ℕ) : Sparse (source A l) := by
  induction l with
  | zero => exact s
  | succ l ih => exact (layer_rule A l).sparse ih

lemma source_window (w : Window A m n) (l : ℕ) : Window (source A l) m n := by
  induction l with
  | zero => exact w
  | succ l ih => exact (layer_rule A l).window ih

lemma trail_source (s : Sparse A) (k l : ℕ) :
    HasTrail (· > ·) (source A l) k ↔ HasTrail (· > ·) (source A (l+k)) 0 := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [(layer_rule A l).decreasing (source_sparse s l),
      show l + (k+1) = (l+1) + k by omega]
    exact ih (l+1)

theorem trail_height (s : Sparse A) (w : Window A m n) (k : ℕ) :
    HasTrail (· > ·) A k ↔ k < height (grid A m n) := by
  have hu := trail_source s k 0
  rw [zero_add] at hu
  refine hu.trans ?_
  have h := (layer_rule A k).increasing (source_sparse s k) (source_window w k) 0
  change HasTrail (· > ·) (source A k) 0 ↔ _
  refine Iff.trans (show HasTrail (· > ·) (source A k) 0 ↔
      HasTrail (· < ·) (source A k) 0 from Iff.rfl) (h.trans ?_)
  have hv := grid_valid A m n
  change 0 < grid A m n k ↔ _
  constructor
  · intro hp
    by_contra! hle
    exact hp.ne' (hv.row_zero hv.height_zero hle)
  · intro hk
    by_contra! hz
    have he : height (grid A m n) ≤ k := by
      unfold height
      rw [dite_eq_left hv.2]
      exact Nat.find_min' hv.2 (Nat.eq_zero_of_le_zero hz)
    exact hk.not_ge he

variable (σ : Equiv.Perm (Fin n))

def dots : ℕ → ℕ → ℕ := pad (permMatrix σ)

lemma dots_iff (i j : ℕ) :
    0 < dots σ i j ↔ ∃ p : Fin n, p.val = i ∧ (σ p).val = j := by
  constructor
  · intro h
    unfold dots pad permMatrix at h
    split_ifs at h with hi hj he
    · exact ⟨⟨i,hi⟩,rfl,congrArg Fin.val he⟩
    all_goals omega
  · rintro ⟨p,rfl,rfl⟩
    simp [dots,pad,permMatrix]

lemma dots_sparse : Sparse (dots σ) := by
  refine ⟨?_,?_,?_⟩
  · intro p q
    unfold dots pad permMatrix
    split_ifs <;> decide
  · intro p q r h g
    obtain ⟨a,rfl,rfl⟩ := (dots_iff σ _ _).mp h
    obtain ⟨b,hb,rfl⟩ := (dots_iff σ _ _).mp g
    rw [Fin.ext hb]
  · intro p q r h g
    obtain ⟨a,rfl,rfl⟩ := (dots_iff σ _ _).mp h
    obtain ⟨b,rfl,hb⟩ := (dots_iff σ _ _).mp g
    rw [σ.injective (Fin.ext hb)]

lemma dots_window : Window (dots σ) n n := by
  intro p q h
  obtain ⟨a,rfl,rfl⟩ := (dots_iff σ _ _).mp h
  exact ⟨a.isLt,(σ a).isLt⟩

def Ordered (r : ℕ → ℕ → Prop) (f : Fin k → Fin n) : Prop :=
  ∀ a b, a < b → r (σ (f a)).val (σ (f b)).val

lemma trail_of_ordered {r : ℕ → ℕ → Prop} {f : Fin (k+1) → Fin n}
    (hf : StrictMono f) (ho : Ordered σ r f) :
    Trail r (dots σ) k (f (Fin.last k)).val (σ (f (Fin.last k))).val := by
  have h := (dots_iff σ _ _).mpr ⟨f (Fin.last k),rfl,rfl⟩
  induction k with
  | zero => exact h
  | succ k ih =>
    let g : Fin (k+1) → Fin n := fun x => f x.castSucc
    have hg : StrictMono g := fun _ _ h' => hf (Fin.castSucc_lt_castSucc_iff.mpr h')
    have hu : Ordered σ r g := fun _ _ h' => ho _ _ (Fin.castSucc_lt_castSucc_iff.mpr h')
    exact ⟨h,(g (Fin.last k)).val,(σ (g (Fin.last k))).val,
      hf (Fin.castSucc_lt_last _), ho _ _ (Fin.castSucc_lt_last _),
      ih hg hu ((dots_iff σ _ _).mpr ⟨g (Fin.last k),rfl,rfl⟩)⟩

lemma ordered_of_trail {r : ℕ → ℕ → Prop}
    (ht : ∀ {a b c}, r a b → r b c → r a c)
    (t : Trail r (dots σ) k i j) :
    ∃ f : Fin (k+1) → Fin n, StrictMono f ∧ Ordered σ r f ∧
      (f (Fin.last k)).val = i ∧ (σ (f (Fin.last k))).val = j := by
  induction k generalizing i j with
  | zero =>
    obtain ⟨p,rfl,rfl⟩ := (dots_iff σ _ _).mp (trail_end t)
    exact ⟨fun _ => p,fun a b hab => by omega,fun a b hab => by omega,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨h,x,y,hx,hy,u⟩ := t
    obtain ⟨p,rfl,rfl⟩ := (dots_iff σ _ _).mp h
    obtain ⟨f,hf,ho,rfl,rfl⟩ := ih u
    let g : Fin (k+1+1) → Fin n := Fin.snoc f p
    have gl : g (Fin.last (k+1)) = p := Fin.snoc_last _ _
    have gc (a : Fin (k+1)) : g a.castSucc = f a := Fin.snoc_castSucc _ _ _
    refine ⟨g,?_,?_,by rw [gl],by rw [gl]⟩
    · intro a b
      induction b using Fin.lastCases with
      | last =>
        intro hlt
        induction a using Fin.lastCases with
        | last => exact (hlt.false).elim
        | cast a =>
          rw [gc,gl]
          exact (hf.monotone (Fin.le_last a)).trans_lt hx
      | cast b =>
        intro hlt
        induction a using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hlt).elim
        | cast a =>
          rw [gc,gc]
          exact hf (Fin.castSucc_lt_castSucc_iff.mp hlt)
    · intro a b
      induction b using Fin.lastCases with
      | last =>
        intro hlt
        induction a using Fin.lastCases with
        | last => exact (hlt.false).elim
        | cast a =>
          rw [gc,gl]
          rcases lt_or_eq_of_le (Fin.le_last a) with ha | ha
          · exact ht (ho _ _ ha) hy
          · rw [ha]; exact hy
      | cast b =>
        intro hlt
        induction a using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hlt).elim
        | cast a =>
          rw [gc,gc]
          exact ho _ _ (Fin.castSucc_lt_castSucc_iff.mp hlt)

def Increasing (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ StrictMono (σ ∘ f)

def Decreasing (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f)

lemma increasing_trail (k : ℕ) : Increasing σ (k+1) ↔ HasTrail (· < ·) (dots σ) k := by
  constructor
  · rintro ⟨f,hf,ho⟩
    exact ⟨_,_,trail_of_ordered σ (r := (· < ·)) hf (fun _ _ h => ho h)⟩
  · rintro ⟨i,j,t⟩
    obtain ⟨f,hf,ho,_,_⟩ := ordered_of_trail σ (r := (· < ·)) (fun h g => Nat.lt_trans h g) t
    exact ⟨f,hf,fun _ _ h => ho _ _ h⟩

lemma decreasing_trail (k : ℕ) : Decreasing σ (k+1) ↔ HasTrail (· > ·) (dots σ) k := by
  constructor
  · rintro ⟨f,hf,ho⟩
    exact ⟨_,_,trail_of_ordered σ (r := (· > ·)) hf (fun _ _ h => ho h)⟩
  · rintro ⟨i,j,t⟩
    obtain ⟨f,hf,ho,_,_⟩ := ordered_of_trail σ (r := (· > ·))
      (fun h g => Nat.lt_trans g h) t
    exact ⟨f,hf,fun _ _ h => ho _ _ h⟩

theorem schensted_increasing (k : ℕ) : Increasing σ k ↔ k ≤ (rs n σ).1.val 0 := by
  cases k with
  | zero =>
    exact iff_of_true ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (Nat.zero_le _)
  | succ k =>
    rw [increasing_trail]
    exact (layer_rule (dots σ) 0).increasing (dots_sparse σ) (dots_window σ) k

theorem schensted_decreasing (k : ℕ) : Decreasing σ k ↔ k ≤ height (rs n σ).1.val := by
  cases k with
  | zero =>
    exact iff_of_true ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (Nat.zero_le _)
  | succ k =>
    rw [decreasing_trail]
    exact trail_height (dots_sparse σ) (dots_window σ) k

theorem longest_increasing : IsGreatest {k | Increasing σ k} ((rs n σ).1.val 0) :=
  ⟨(schensted_increasing σ _).mpr le_rfl,fun _ h => (schensted_increasing σ _).mp h⟩

theorem longest_decreasing : IsGreatest {k | Decreasing σ k} (height (rs n σ).1.val) :=
  ⟨(schensted_decreasing σ _).mpr le_rfl,fun _ h => (schensted_decreasing σ _).mp h⟩

end SymmetricTableauxAndCodingBounds.Tableau
