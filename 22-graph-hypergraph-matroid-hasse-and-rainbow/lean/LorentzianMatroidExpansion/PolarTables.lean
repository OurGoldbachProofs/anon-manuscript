module
public import LorentzianMatroidExpansion.Inertia
public import Mathlib.Data.Multiset.AddSub

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

/-! A degree d polynomial is stored by the entries D^s f(0) for |s|=d.
Only that layer is read. Ordinary coefficients are obtained by dividing by s!. -/

abbrev Table (I : Type) := Multiset I → ℝ
variable {I : Type}

def slot (p : Table I) (i : I) : Table I := fun s => p (i ::ₘ s)
def hess (p : Table I) (s : Multiset I) : Kernel I := fun i j => p (i ::ₘ j ::ₘ s)

theorem hsymmetric (p : Table I) (s : Multiset I) : Symm (hess p s) :=
  fun i j => congrArg p (Multiset.cons_swap i j s)

def NN (p : Table I) := ∀ s, 0 ≤ p s

section
variable [DecidableEq I]

/-- One-sided discrete basis exchange, including repeated coordinates. -/
def MConvex (d : ℕ) (p : Table I) : Prop :=
  ∀ (s t : Multiset I) (i : I), s.card + 1 = d → t.card = d →
    0 < p (i ::ₘ s) → 0 < p t → t.count i ≤ s.count i →
      ∃ j, s.count j < t.count j ∧ 0 < p (j ::ₘ s)

variable [Fintype I]

structure Lorentzian (d : ℕ) (p : Table I) : Prop where
  nn : NN p
  exch : MConvex d p
  test : ∀ s : Multiset I, s.card + 2 = d → OnePos (hess p s)

variable {p : Table I} {d : ℕ}

theorem Lorentzian.atSlot (hp : Lorentzian (d+1) p) (a : I) :
    Lorentzian d (slot p a) where
  nn s := hp.nn _
  exch s t i hs ht h1 h2 hi := by
    unfold LorentzianMatroidExpansion.slot at h1 h2 ⊢
    rw [Multiset.cons_swap] at h1
    obtain ⟨j,hj,h⟩ := hp.exch (a ::ₘ s) (a ::ₘ t) i
      (by simp [hs]) (by simp [ht]) h1 h2 (by simpa [Multiset.count_cons] using hi)
    rw [Multiset.cons_swap] at h
    exact ⟨j, by simpa [Multiset.count_cons] using hj, h⟩
  test s hs := by
    have e : hess (slot p a) s = hess p (a ::ₘ s) := by
      funext x y
      unfold hess LorentzianMatroidExpansion.slot
      rw [Multiset.cons_swap a x, Multiset.cons_swap a y]
    rw [e]
    exact hp.test _ (by simp; omega)

end
variable [Fintype I] {p : Table I} {d : ℕ}

def deriv (v : Vec I) (p : Table I) : Table I := fun s => ∑ i, v i * p (i ::ₘ s)

def mix (p : Table I) : List (Vec I) → Table I :=
  List.rec (motive := fun _ => Table I) p (fun v _ q => deriv v q)

theorem mix_nil (p : Table I) : mix p [] = p := rfl

theorem mix_cons (p : Table I) (v : Vec I) (vs : List (Vec I)) :
    mix p (v :: vs) = deriv v (mix p vs) := rfl

def Good (d : ℕ) (p : Table I) :=
  ∀ vs : List (Vec I), vs.length + 2 = d → (∀ v ∈ vs, ∀ i, 0 ≤ v i) →
    OnePos (hess (mix p vs) 0)

theorem mix_slot (p : Table I) (vs : List (Vec I)) (a : I) :
    mix (slot p a) vs = slot (mix p vs) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [mix_cons, ih, mix_cons]
    funext s
    exact sum_congr rfl fun i _ => by simp only [slot, Multiset.cons_swap a i]

theorem deriv_point [DecidableEq I] (p : Table I) (i : I) : deriv (point i) p = slot p i := by
  funext s
  simp [deriv, point, ite_mul, slot]

theorem deriv_comm (p : Table I) (u v : Vec I) :
    deriv u (deriv v p) = deriv v (deriv u p) := by
  funext s
  simp only [deriv, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [Multiset.cons_swap i j]; ring

theorem mix_deriv (p : Table I) (vs : List (Vec I)) (v : Vec I) :
    mix (deriv v p) vs = deriv v (mix p vs) := by
  induction vs with
  | nil => rfl
  | cons u vs ih => rw [mix_cons, ih, mix_cons, deriv_comm]

theorem Good.deriv (hp : Good (d+1) p) {v : Vec I} (hv : ∀ i, 0 ≤ v i) :
    Good d (deriv v p) := by
  intro vs hvs h
  rw [mix_deriv]
  exact hp (v :: vs) (by simp; omega) (by simp [hv]; exact h)

theorem NN.deriv (hp : NN p) {v : Vec I} (hv : ∀ i, 0 ≤ v i) : NN (deriv v p) :=
  fun _ => sum_nonneg fun i _ => mul_nonneg (hv i) (hp _)

theorem NN.mix (hp : NN p) {vs : List (Vec I)} (hv : ∀ v ∈ vs, ∀ i, 0 ≤ v i) :
    NN (mix p vs) := by
  induction vs with
  | nil => exact hp
  | cons v vs ih => exact (ih fun u hu => hv u (by simp [hu])).deriv (hv v (by simp))

theorem mix_support (hp : NN p) {vs : List (Vec I)} (hv : ∀ v ∈ vs, ∀ i, 0 < v i)
    (s : Multiset I) :
    0 < mix p vs s ↔ ∃ t : Multiset I, t.card = vs.length ∧ 0 < p (s + t) := by
  induction vs generalizing s with
  | nil => simp [mix_nil]
  | cons v vs ih =>
    have vv := hv v (by simp)
    have ut : ∀ u ∈ vs, ∀ i, 0 < u i := fun u hu => hv u (by simp [hu])
    rw [mix_cons, deriv, sum_pos_iff_of_nonneg
      (fun i _ => mul_nonneg (vv i).le (hp.mix (fun u hu j => (ut u hu j).le) _))]
    constructor
    · rintro ⟨i,_,h⟩
      obtain ⟨t,ht,e⟩ := (ih ut _).mp (pos_of_mul_pos_right h (vv i).le)
      exact ⟨i ::ₘ t, by simp [ht], by simpa using e⟩
    · rintro ⟨t,ht,e⟩
      obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by simp [ht])
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hi
      exact ⟨i,mem_univ _,mul_pos (vv i) ((ih ut _).mpr
        ⟨t,by simpa using ht,by simpa using e⟩)⟩

end LorentzianMatroidExpansion
