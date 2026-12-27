import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.TranslateIntersection

variable {G : Type*} [AddCommGroup G]

/-- Intersection of translates by sums of at most n elements. -/
def core (S Z : Set G) : ℕ → Set G
  | 0 => Z
  | n+1 => {x | x ∈ core S Z n ∧ ∀ s ∈ S, x+s ∈ core S Z n}

def BoundedCuts (Z : Set G) (b : ℕ) : Prop :=
  ∀ S : Set G, ∃ r : ℕ → ℕ, (∀ n, r n ≤ b) ∧
    ∀ n, core S Z n ≠ core S Z (n+1) → r n < r (n+1)

def periods (W : Set G) : AddSubgroup G where
  carrier := {g | ∀ x, x+g ∈ W ↔ x ∈ W}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]
    exact (hb (x+a)).trans (ha x)
  neg_mem' := by
    intro a ha x
    simpa using (ha (x + -a)).symm

theorem coreSubset (S Z : Set G) (n : ℕ) : core S Z n ⊆ Z := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact fun _ hx => ih hx.1

theorem plateau {S Z : Set G} {b : ℕ} (hb : BoundedCuts Z b) :
    ∃ n ≤ b, core S Z n = core S Z (n+1) := by
  obtain ⟨r, up, inc⟩ := hb S
  by_contra! h
  have aux (n : ℕ) (hn : n ≤ b+1) : n ≤ r n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk := Nat.le_of_succ_le_succ hn
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hk)) (inc k (h k hk)))
  exact Nat.not_succ_le_self b ((aux (b+1) le_rfl).trans (up _))

theorem periodsContain {S Z : Set G} {n : ℕ}
    (hs : ∀ s ∈ S, -s ∈ S) (eq : core S Z n = core S Z (n+1)) :
    S ⊆ (periods (core S Z n) : Set G) := by
  have step (x : G) (hx : x ∈ core S Z n) (s : G) (h : s ∈ S) :
      x+s ∈ core S Z n := by
    rw [eq] at hx
    exact hx.2 s h
  intro s h x
  exact ⟨fun hx => by simpa using step (x+s) hx (-s) (hs s h), fun hx => step x hx s h⟩

theorem properPeriods {S Z : Set G} {n : ℕ} (hz : Z ≠ Set.univ)
    (ho : 0 ∈ core S Z n) : periods (core S Z n) ≠ ⊤ := by
  intro he
  apply hz
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ periods (core S Z n) := he.symm ▸ AddSubgroup.mem_top x
  have ht : 0+x ∈ core S Z n := (hx 0).mpr ho
  exact coreSubset S Z n (by simpa using ht)

def QuadraticBound (q : G → ℝ) : Prop :=
  q 0 = 0 ∧ (∀ x, q (-x) = q x) ∧ ∀ x y, q (x+y) ≤ 2*q x + 2*q y

theorem entersCore (R : AddSubgroup G) {q : G → ℝ} {Z : Set G} {h : ℝ} (hq : QuadraticBound q)
    (hh : 0 ≤ h) (n : ℕ) (hz : ∀ x ∈ R, q x ≤ 4^n*h → x ∈ Z) :
    ∀ x ∈ R, q x ≤ h → x ∈ core {s | s ∈ R ∧ q s ≤ h} Z n := by
  induction n generalizing h with
  | zero => simpa [core] using hz
  | succ n ih =>
    let S := {s | s ∈ R ∧ q s ≤ h}
    have mono (k : ℕ) : core {s | s ∈ R ∧ q s ≤ 4*h} Z k ⊆ core S Z k := by
      induction k with
      | zero => exact Set.Subset.rfl
      | succ k ihk =>
        intro x hx
        exact ⟨ihk hx.1,fun s hs => ihk (hx.2 s ⟨hs.1,le_trans hs.2 (by linarith)⟩)⟩
    have h' := ih (show 0 ≤ 4*h by positivity) (fun x hr hx => hz x hr (by
      rw [pow_succ, mul_assoc]
      exact hx))
    intro x hr hx
    refine ⟨mono n (h' x hr (by linarith)), ?_⟩
    intro s hs
    exact mono n (h' (x+s) (R.add_mem hr hs.1) (by linarith [hq.2.2 x s,hs.2]))

theorem smallSubgroup (R : AddSubgroup G) {q : G → ℝ} {Z : Set G} {h : ℝ} {b : ℕ}
    (hq : QuadraticBound q) (hh : 0 ≤ h) (hp : Z ≠ Set.univ)
    (hc : BoundedCuts Z b) (hz : ∀ x ∈ R, q x ≤ 4^b*h → x ∈ Z) :
    ∃ n ≤ b, let W := core {s | s ∈ R ∧ q s ≤ h} Z n
             0 ∈ W ∧ periods W ≠ ⊤ ∧ {s | s ∈ R ∧ q s ≤ h} ⊆ (periods W : Set G) := by
  let S := {s | s ∈ R ∧ q s ≤ h}
  obtain ⟨n,hn,eq⟩ := plateau (S := S) hc
  have ho : 0 ∈ core S Z n := by
    apply entersCore R hq hh n _ 0 R.zero_mem (hq.1.le.trans hh)
    intro x hr hx
    exact hz x hr (hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hh))
  have hneg : ∀ s ∈ S, -s ∈ S := fun s hs => ⟨R.neg_mem hs.1,(hq.2.1 s).le.trans hs.2⟩
  exact ⟨n,hn,ho,properPeriods hp ho,periodsContain hneg eq⟩

end UniformLangHeight.TranslateIntersection

#print axioms UniformLangHeight.TranslateIntersection.coreSubset
#print axioms UniformLangHeight.TranslateIntersection.plateau
#print axioms UniformLangHeight.TranslateIntersection.periodsContain
#print axioms UniformLangHeight.TranslateIntersection.properPeriods
#print axioms UniformLangHeight.TranslateIntersection.entersCore
#print axioms UniformLangHeight.TranslateIntersection.smallSubgroup
