module
public import LorentzianMatroidExpansion.PolarTables
public import LorentzianMatroidExpansion.MinorWallMason

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.MinorWall

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {A : Kernel I}

theorem cross_support (hs : Symm A) (hn : ∀ i j, 0 ≤ A i j) (ho : OnePos A)
    (i a b c : I) (hi : 0 < A i a) (hb : 0 < A b c) :
    0 < A b a ∨ 0 < A c a := by
  by_contra! h
  have hba := h.1.antisymm (hn b a)
  have hca := h.2.antisymm (hn c a)
  let y := (1 : ℝ) • point b + (1 : ℝ) • point c
  have hy : 0 < form A y y := by
    unfold y
    rw [hs.expand, form_point, form_point, form_point]
    linarith only [hb, hn b b, hn c c]
  have hya : form A y (point a) = 0 := by
    unfold y
    rw [form_left, form_point, form_point, hba, hca]
    ring
  let B := form A y (point i) ^ 2
  let t := B / (form A y y * A i a) + 1
  have hd := mul_pos hy hi
  have ht : form A y y * A i a * t = B + form A y y * A i a := by
    unfold t
    rw [mul_add, mul_div_cancel₀ B hd.ne', mul_one]
  have hh := ho y ((1 : ℝ) • point i + t • point a) hy
  rw [hs.expand 1 t (point i) (point a), form_point, form_point, form_point,
    hs.flip y (1 • point i + t • point a), form_left A 1 t (point i) (point a) y,
    hs.flip (point a) y, hya, hs.flip (point i) y] at hh
  simp only [one_pow, mul_one, one_mul, mul_zero, add_zero] at hh
  change _ ≤ B at hh
  linarith only [hh, ht, hd, mul_nonneg hy.le (hn i i),
    mul_nonneg hy.le (mul_nonneg (sq_nonneg t) (hn a a)),
    show 0 ≤ B from sq_nonneg _]

/-- In degree two the nonnegative Hessian test already forces exchange,
even when the diagonal is nonzero. -/
theorem quadratic_iff (p : Table I) :
    Lorentzian 2 p ↔ NN p ∧ OnePos (hess p 0) := by
  constructor
  · intro h
    exact ⟨h.nn, h.test 0 (by simp)⟩
  rintro ⟨hn, ho⟩
  refine ⟨hn, ?_, ?_⟩
  · intro s t i hs ht hi hb _
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card = 1)
    obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp ht
    have h := cross_support (hsymmetric p 0) (fun _ _ => hn _) ho i a b c hi hb
    by_cases hba : b = a
    · subst b
      refine ⟨c, ?_, ?_⟩
      · change Multiset.count c {a} < Multiset.count c (a ::ₘ {c})
        simp [Multiset.count_cons, Multiset.count_singleton]
      · change 0 < p (c ::ₘ a ::ₘ 0)
        rw [Multiset.cons_swap]
        exact hb
    by_cases hca : c = a
    · subst c
      refine ⟨b, ?_, hb⟩
      change Multiset.count b {a} < Multiset.count b (b ::ₘ {a})
      simp
    rcases h with h | h
    · refine ⟨b, ?_, h⟩
      change Multiset.count b {a} < Multiset.count b (b ::ₘ {c})
      simp [Multiset.count_singleton, hba]
    · refine ⟨c, ?_, h⟩
      change Multiset.count c {a} < Multiset.count c (b ::ₘ {c})
      simp [Multiset.count_cons, hca]
  · intro s hs
    rw [Multiset.card_eq_zero.mp (by omega : s.card = 0)]
    exact ho

open scoped Classical in
def quadratic (K : Kernel I) : Table I := fun s =>
  if h : ∃ z : I × I, s = z.1 ::ₘ z.2 ::ₘ 0 then
    K h.choose.1 h.choose.2 else 0

theorem quadratic_hessian (hs : Symm A) : hess (quadratic A) 0 = A := by
  funext i j
  change quadratic A (i ::ₘ j ::ₘ 0) = _
  unfold quadratic
  split
  next h =>
    obtain ⟨a, b, hab⟩ : ∃ a b, h.choose = (a,b) := ⟨_, _, rfl⟩
    have e := h.choose_spec
    rw [hab] at e ⊢
    change i ::ₘ j ::ₘ 0 = a ::ₘ b ::ₘ 0 at e
    change A a b = A i j
    rcases Multiset.cons_eq_cons.mp e with ⟨rfl, he⟩ | ⟨_, s, e₁, e₂⟩
    · rw [Multiset.cons_zero, Multiset.cons_zero, Multiset.singleton_inj] at he
      rw [he]
    · have hz : s = 0 := Multiset.card_eq_zero.mp (by
        have hh := congrArg Multiset.card e₁
        simpa using hh.symm)
      subst s
      simp only [Multiset.cons_zero, Multiset.singleton_inj] at e₁ e₂
      rw [e₁, e₂, hs]
  next h => exact (h ⟨(i,j),rfl⟩).elim

theorem quadratic_lorentzian (hs : Symm A) (hn : ∀ i j, 0 ≤ A i j) (ho : OnePos A) :
    Lorentzian 2 (quadratic A) := by
  rw [quadratic_iff, quadratic_hessian hs]
  refine ⟨?_, ho⟩
  intro s
  unfold quadratic
  split
  · exact hn _ _
  · exact le_rfl

variable {C : Type} [Fintype C] [DecidableEq C]

theorem parallel_lorentzian (c : I → C) (w : Vec I) (hw : ∀ i, 0 ≤ w i) :
    Lorentzian 2 (quadratic (parallel c w)) := by
  apply quadratic_lorentzian _ _ (parallel_signature c w)
  · intro i j
    simp only [parallel, eq_comm (a := c i) (b := c j), mul_comm (w i)]
  · intro i j
    unfold parallel
    split
    · exact le_rfl
    · exact mul_nonneg (hw i) (hw j)

theorem tilted_lorentzian : Lorentzian 2 (quadratic tilted) := by
  apply quadratic_lorentzian _ _ tilted_signature
  · intro i j
    simp only [tilted, eq_comm (a := i) (b := j), eq_comm (a := i.val / 2) (b := j.val / 2)]
  · intro i j
    unfold tilted
    split_ifs <;> norm_num

theorem common_not_lorentzian : ¬Lorentzian 2 (quadratic common) := by
  have hs : Symm common := by
    intro i j
    simp only [common, ne_eq, eq_comm (a := i.val / 2) (b := j.val / 2),
      eq_comm (a := i.val % 2) (b := j.val % 2)]
  rw [quadratic_iff, quadratic_hessian hs]
  exact fun h => common_not_one h.2

end LorentzianMatroidExpansion.MinorWall
