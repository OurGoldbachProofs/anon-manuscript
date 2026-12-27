module
public import LorentzianMatroidExpansion.MinorWallQuadratic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.MinorWall

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {A : Kernel I}

theorem margin_pos (hn : ∀ i j, 0 ≤ A i j) (x : Vec I) (hx : ∀ i, 0 < x i)
    (i j : I) (hij : 0 < A i j) : 0 < form A (point i) x := by
  have e : form A (point i) x = ∑ a, A i a * x a := by
    simp [form, point, mul_ite, ite_mul]
  rw [e]
  exact sum_pos' (fun a _ => mul_nonneg (hn i a) (hx a).le)
    ⟨j, mem_univ _, mul_pos hij (hx j)⟩

theorem margin_nonneg (hn : ∀ i j, 0 ≤ A i j) (x : Vec I) (hx : ∀ i, 0 < x i)
    (i : I) : 0 ≤ form A (point i) x := by
  have e : form A (point i) x = ∑ a, A i a * x a := by
    simp [form, point, mul_ite, ite_mul]
  rw [e]
  exact sum_nonneg (fun a _ => mul_nonneg (hn i a) (hx a).le)

/-- The degree-two Rayleigh inequality follows from testing the positive
direction which balances the two first derivatives. -/
theorem rayleigh (hs : Symm A) (hn : ∀ i j, 0 ≤ A i j) (ho : OnePos A)
    (x : Vec I) (hx : ∀ i, 0 < x i) (i j : I) :
    A i j * (form A x x / 2) ≤ form A (point i) x * form A (point j) x := by
  rcases (hn i j).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (margin_nonneg hn x hx i) (margin_nonneg hn x hx j)
  let a := form A (point i) x
  let b := form A (point j) x
  have ha : 0 < a := margin_pos hn x hx i j h
  have hb : 0 < b := margin_pos hn x hx j i (by rw [hs j i]; exact h)
  let u := b • point i + a • point j
  have hq : 2 * a * b * A i j ≤ form A u u := by
    unfold u
    rw [hs.expand, form_point, form_point, form_point]
    linarith only [mul_nonneg (sq_nonneg b) (hn i i), mul_nonneg (sq_nonneg a) (hn j j)]
  have hu := lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hb) h) hq
  have hxx : 0 ≤ form A x x := sum_nonneg fun k _ =>
    sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hn k l) (hx k).le) (hx l).le
  have hu' := (mul_le_mul_of_nonneg_right hq hxx).trans (ho u x hu)
  have e : form A u x = 2 * a * b := by
    rw [show u = b • point i + a • point j from rfl, form_left]
    change b * a + a * b = _
    ring
  rw [e] at hu'
  change _ ≤ a * b
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [hu']

theorem rank_two_rayleigh {p : Table I} (hp : Lorentzian 2 p) (x : Vec I)
    (hx : ∀ i, 0 < x i) (i j : I) :
    hess p 0 i j * (form (hess p 0) x x / 2) ≤
      form (hess p 0) (point i) x * form (hess p 0) (point j) x :=
  rayleigh (hsymmetric p 0) (fun _ _ => hp.nn _) ((quadratic_iff p).mp hp).2 x hx i j

theorem covariance_nonpos {p : Table I} (hp : Lorentzian 2 p) (x : Vec I)
    (hx : ∀ i, 0 < x i) (i j : I) (hZ : 0 < form (hess p 0) x x / 2) :
    let Z := form (hess p 0) x x / 2
    x i * x j * hess p 0 i j / Z -
      (x i * form (hess p 0) (point i) x / Z) *
        (x j * form (hess p 0) (point j) x / Z) ≤ 0 := by
  dsimp
  apply sub_nonpos.mpr
  rw [div_mul_div_comm]
  have h := mul_le_mul_of_nonneg_left (rank_two_rayleigh hp x hx i j)
    (mul_pos (hx i) (hx j)).le
  apply (div_le_div_iff₀ hZ (mul_pos hZ hZ)).mpr
  linarith only [mul_le_mul_of_nonneg_right h hZ.le]

end LorentzianMatroidExpansion.MinorWall
namespace LorentzianMatroidExpansion.MinorWall
open Finset

variable {C I : Type} [Fintype C] [Fintype I]

theorem variance_identity (w : Vec C) :
    ∑ i, ∑ j, (w i - w j)^2 =
      2 * ((Fintype.card C : ℝ) * ∑ i, w i ^ 2 - (∑ i, w i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

variable [DecidableEq C]

theorem parallel_deficit (c : I → C) (w : Vec I) :
    ∑ i, ∑ j, (groupMass c w i - groupMass c w j)^2 =
      2 * (((Fintype.card C : ℝ) - 1) * (∑ i, w i)^2 -
        2 * (Fintype.card C : ℝ) * pairs (parallel c w)) := by
  rw [variance_identity, group_total]
  linarith only [congrArg (fun z => (Fintype.card C : ℝ) * z) (pair_identity c w)]

/-- Equality in the class-count version of Mason is exactly equality of
total weight across the classes. -/
theorem parallel_equality (c : I → C) (w : Vec I) :
    2 * (Fintype.card C : ℝ) * pairs (parallel c w) =
      ((Fintype.card C : ℝ) - 1) * (∑ i, w i)^2 ↔
      ∀ i j, groupMass c w i = groupMass c w j := by
  have hd := parallel_deficit c w
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hd
    intro i j
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ univ) => sum_nonneg (fun _ _ => sq_nonneg _))).mp hd i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro he
    have h0 : ∑ i, ∑ j, (groupMass c w i - groupMass c w j)^2 = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      rw [he i j, sub_self, zero_pow (by decide : 2 ≠ 0)]
    linarith only [hd, h0]

end LorentzianMatroidExpansion.MinorWall
