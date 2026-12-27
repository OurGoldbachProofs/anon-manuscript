module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

namespace Cube

abbrev Vertex := Bool × Bool × Bool
abbrev Two := Vertex → Vertex → ℚ
abbrev Four := Vertex → Vertex → Vertex → Vertex → ℚ

def sign (x : Bool) : ℚ := if x then -1 else 1

def eps (x y : Bool) : ℚ := if x = y then 0 else sign x

def bar (x : Vertex) : Vertex := (!x.1, !x.2.1, !x.2.2)

def parity (x : Vertex) : ℚ := sign x.1 * sign x.2.1 * sign x.2.2

def J (x y : Vertex) : ℚ := eps x.1 y.1 * eps x.2.1 y.2.1 * eps x.2.2 y.2.2

theorem bar_bar (x : Vertex) : bar (bar x) = x := by simp [bar]

theorem opposite (x : Bool) : sign (!x) = -sign x := by cases x <;> norm_num [sign]

theorem sign_nonzero (x : Bool) : sign x ≠ 0 := by cases x <;> norm_num [sign]

theorem parity_nonzero (x : Vertex) : parity x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sign_nonzero _) (sign_nonzero _)) (sign_nonzero _)

theorem eps_bar (x : Bool) : eps x (!x) = sign x := by cases x <;> rfl

theorem pairing (x : Vertex) : J x (bar x) = parity x := by
  simp [J, bar, eps_bar, parity]

theorem alternates (x y : Vertex) : J y x = - J x y := by
  have he : ∀ a b, eps b a = -eps a b := by
    intro a b
    cases a <;> cases b <;> norm_num [eps, sign]
  unfold J
  rw [he x.1 y.1, he x.2.1 y.2.1, he x.2.2 y.2.2]
  ring

/-- Column i is c(i) times basis vector p(i). -/
structure Op where
  p : Vertex → Vertex
  c : Vertex → ℚ

def X (b : Bool) : Op :=
  ⟨fun x => (if b then !x.1 else x.1, x.2), fun x => sign x.1⟩

def Y (b : Bool) : Op :=
  ⟨fun x => (x.1, if b then !x.2.1 else x.2.1, x.2.2), fun x => sign x.2.1⟩

def Z (b : Bool) : Op :=
  ⟨fun x => (x.1, x.2.1, if b then !x.2.2 else x.2.2), fun x => sign x.2.2⟩

def small : Set Op := {T | ∃ b, T = X b ∨ T = Y b ∨ T = Z b}

def preserves (T : Op) (f : Two) : Prop :=
  ∀ x y, T.c x * f (T.p x) y + T.c y * f x (T.p y) = 0

def large : Set Op := {T | Function.Involutive T.p ∧ preserves T J}

def forms (A : Set Op) : Submodule ℚ Two where
  carrier := {f | ∀ T ∈ A, preserves T f}
  zero_mem' := by intro T _ x y; simp
  add_mem' := by
    intro f g hf hg T ht x y
    simp only [Pi.add_apply]
    linear_combination hf T ht x y + hg T ht x y
  smul_mem' := by
    intro a f hf T ht x y
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hf T ht x y

theorem eps_move (b u v : Bool) :
    sign u * eps (if b then !u else u) v +
    sign v * eps u (if b then !v else v) = 0 := by
  cases b <;> cases u <;> cases v <;> norm_num [eps, sign]

theorem contained : small ⊆ large := by
  rintro T ⟨b, rfl | rfl | rfl⟩
  · constructor
    · intro x
      cases b <;> simp [X]
    · intro x y
      unfold J
      simp only [X]
      linear_combination eps x.2.1 y.2.1 * eps x.2.2 y.2.2 * eps_move b x.1 y.1
  · constructor
    · intro x
      cases b <;> simp [Y]
    · intro x y
      simp only [J, Y]
      linear_combination eps x.1 y.1 * eps x.2.2 y.2.2 * eps_move b x.2.1 y.2.1
  · constructor
    · intro x
      cases b <;> simp [Z]
    · intro x y
      simp only [J, Z]
      linear_combination eps x.1 y.1 * eps x.2.1 y.2.1 * eps_move b x.2.2 y.2.2

theorem j_large : J ∈ forms large := fun _ h => h.2

theorem on_bar {f : Two} (h : f ∈ forms small) {x y : Vertex} (hn : f x y ≠ 0) :
    y = bar x := by
  have step : ∀ a b, sign a * f x y + sign b * f x y = 0 → b = !a := by
    intro a b he
    cases a <;> cases b <;> norm_num [sign] at he ⊢ <;> exact (hn (by linarith)).elim
  exact Prod.ext (step x.1 y.1 (h (X false) ⟨false, .inl rfl⟩ x y))
    (Prod.ext (step x.2.1 y.2.1 (h (Y false) ⟨false, .inr (.inl rfl)⟩ x y))
      (step x.2.2 y.2.2 (h (Z false) ⟨false, .inr (.inr rfl)⟩ x y)))

theorem connected (d : Vertex → ℚ)
    (hx : ∀ x, d ((X true).p x) = d x)
    (hy : ∀ x, d ((Y true).p x) = d x)
    (hz : ∀ x, d ((Z true).p x) = d x) (x : Vertex) :
    d x = d (false,false,false) := by
  obtain ⟨a,b,c⟩ := x
  calc
    d (a,b,c) = d (false,b,c) := by
      cases a
      · rfl
      · exact hx (false,b,c)
    _ = d (false,false,c) := by
      cases b
      · rfl
      · exact hy (false,false,c)
    _ = d (false,false,false) := by
      cases c
      · rfl
      · exact hz (false,false,false)

theorem ratio_fixed {f : Two} (h : f ∈ forms small) (T : Op) (ht : T ∈ small)
    (htb : ∀ x, T.p (bar x) = bar (T.p x)) (hc : ∀ x, T.c x ≠ 0) (x : Vertex) :
    f (T.p x) (bar (T.p x)) / parity (T.p x) = f x (bar x) / parity x := by
  have he := h T ht x (bar (T.p x))
  have hj := (contained ht).2 x (bar (T.p x))
  rw [htb, (contained ht).1 x] at he hj
  rw [pairing, pairing] at hj
  apply (div_eq_div_iff (parity_nonzero _) (parity_nonzero _)).mpr
  apply mul_left_cancel₀ (hc x)
  linear_combination parity x * he - f x (bar x) * hj

theorem unique_form {f : Two} (h : f ∈ forms small) : ∃ t : ℚ, f = t • J := by
  let d := fun x => f x (bar x) / parity x
  have he := connected d
    (ratio_fixed h (X true) ⟨true,.inl rfl⟩ (fun _ => rfl) (fun _ => sign_nonzero _))
    (ratio_fixed h (Y true) ⟨true,.inr (.inl rfl)⟩ (fun _ => rfl) (fun _ => sign_nonzero _))
    (ratio_fixed h (Z true) ⟨true,.inr (.inr rfl)⟩ (fun _ => rfl) (fun _ => sign_nonzero _))
  refine ⟨d (false,false,false), ?_⟩
  funext x y
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = bar x
  · subst y
    rw [← he x, pairing]
    exact (div_mul_cancel₀ _ (parity_nonzero x)).symm
  · have hj : J ∈ forms small := fun T ht => j_large T (contained ht)
    have hf : f x y = 0 := by_contra fun hn => hy (on_bar h hn)
    have hg : J x y = 0 := by_contra fun hn => hy (on_bar hj hn)
    rw [hf, hg, mul_zero]

theorem forms_equal : forms small = forms large := by
  refine le_antisymm ?_ (fun _ h T ht => h T (contained ht))
  intro f hf
  obtain ⟨t, rfl⟩ := unique_form hf
  exact (forms large).smul_mem t j_large

end Cube

end MumfordTateCycleLifting
