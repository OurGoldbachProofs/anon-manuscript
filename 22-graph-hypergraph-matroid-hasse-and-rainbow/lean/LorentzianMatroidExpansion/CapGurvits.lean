module
public import LorentzianMatroidExpansion.CapTangent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset

variable {I : Type} {p : Table I} {x y : Vec I}

variable [DecidableEq I]

def raised (x : Vec I) (i : I) (t : ℝ) : Vec I := x + t • point i

theorem raised_pos (hx : ∀ j, 0 < x j) (i : I) {t : ℝ} (ht : 0 < t) :
    ∀ j, 0 < raised x i t j := by
  intro j
  simp only [raised, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point]
  split
  · rw [mul_one]
    exact add_pos (hx j) ht
  · simpa using hx j

theorem raised_prod (s : Finset I) {i : I} (hi : i ∉ s) (x : Vec I) (t : ℝ) :
    ∏ j ∈ insert i s, raised x i t j = (x i + t) * ∏ j ∈ s, x j := by
  rw [prod_insert hi]
  congr 1
  · simp [raised, point]
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp [raised, point, hji]

variable [Fintype I]

theorem raised_tangent (p : Table I) (n : ℕ) (x : Vec I) (i : I) (t : ℝ) :
    diag (deriv (raised x i t) p) n x =
      diag p (n+1) x + t * diag (slot p i) n x := by
  rw [diag_succ, diag, diag, diag, mix_deriv, mix_deriv, mix_slot]
  simp only [deriv, raised, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    point, mul_ite, mul_one, mul_zero, add_mul, sum_add_distrib, ite_mul,
    zero_mul, Fintype.sum_ite_eq', slot]

/-- Keep the ambient index type fixed. After taking a derivative in a
coordinate, its exponent disappears from the capacity denominator. -/
def Lower (s : Finset I) (p : Table I) (c : ℝ) : Prop :=
  ∀ x : Vec I, (∀ i, 0 < x i) →
    c * (s.card : ℝ)^s.card * (∏ i ∈ s, x i) ≤ diag p s.card x

theorem lower_step {s : Finset I} {i : I} (hi : i ∉ s)
    (hp : NN p) (hg : Good (s.card+1) p) {c : ℝ} (hc : 0 < c)
    (h : Lower (insert i s) p c) : Lower s (slot p i) c := by
  unfold Lower at h
  rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at h
  intro x hx
  have he : 0 < diag p (s.card+1) x :=
    lt_of_lt_of_le (mul_pos (mul_pos hc (pow_pos (by positivity) _))
      (prod_pos fun j _ => hx j)) (h x hx)
  have hslot : NN (slot p i) := fun _ => hp _
  have hd := diag_nonneg hslot s.card (fun j => (hx j).le)
  have hsize : 0 < ((s.card : ℝ)+1)^(s.card+1) := by positivity
  have hm := mul_pos (mul_pos hc hsize) (prod_pos (s := s) fun j _ => hx j)
  have hopt := optimize s.card _ _ _ he hd hm (by
    intro t ht
    have ht' := raised_pos hx i ht
    have htan := tangent s.card hp hg hx ht' he
    rw [raised_tangent] at htan
    apply le_trans _ htan
    apply mul_le_mul_of_nonneg_right _ (pow_pos he _).le
    apply le_trans _ (h _ ht')
    rw [raised_prod s hi]
    exact by linarith only [mul_pos hm (hx i)])
  apply le_of_mul_le_mul_left _ hsize
  linarith only [hopt]

theorem lower_coefficient (s : Finset I) (hp : NN p) (hg : Good s.card p)
    {c : ℝ} (hc : 0 ≤ c) (h : Lower s p c) : c ≤ p s.val := by
  rcases hc.eq_or_lt with hc | hc
  · rw [← hc]
    exact hp _
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simpa [diag, mix_nil] using h (fun _ => 1) (fun _ => one_pos)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hg
    have hslot : Good s.card (slot p i) := by
      rw [← deriv_point]
      exact hg.deriv (by intro j; unfold point; split <;> norm_num)
    have hrec := ih (p := slot p i) (fun _ => hp _) hslot (lower_step hi hp hg hc h)
    simpa only [insert_val_of_notMem hi, slot] using hrec

def eval (p : Table I) (d : ℕ) (x : Vec I) : ℝ :=
  diag p d x / (Nat.factorial d : ℝ)

/-- Any product lower bound gives the squarefree coefficient inequality,
with no attainment assumption on the minimizing input. -/
theorem gurvits (hp : NN p) (hg : Good (Fintype.card I) p)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x : Vec I, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ eval p (Fintype.card I) x) :
    C * (Nat.factorial (Fintype.card I) : ℝ) / (Fintype.card I : ℝ)^(Fintype.card I)
      ≤ p (univ : Finset I).val := by
  have hpw : 0 < (Fintype.card I : ℝ)^(Fintype.card I) := by
    by_cases h0 : Fintype.card I = 0
    · simp [h0]
    exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) _
  have hfac : 0 < (Nat.factorial (Fintype.card I) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply lower_coefficient univ hp (by simpa using hg)
    (div_nonneg (mul_nonneg hc hfac.le) hpw.le)
  intro x hx
  rw [card_univ, div_mul_cancel₀ _ hpw.ne']
  have h₁ := (le_div_iff₀ hfac).mp (h x hx)
  linarith only [h₁]

theorem lorentzian_gurvits (hp : Lorentzian (Fintype.card I) p)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x : Vec I, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ eval p (Fintype.card I) x) :
    C * (Nat.factorial (Fintype.card I) : ℝ) / (Fintype.card I : ℝ)^(Fintype.card I)
      ≤ p (univ : Finset I).val :=
  gurvits hp.nn hp.good hc h

/-- Capacity at the all-ones exponent. -/
def capacity (p : Table I) : ℝ :=
  sInf {r | ∃ x : Vec I, (∀ i, 0 < x i) ∧
    r = eval p (Fintype.card I) x / (∏ i, x i)}

theorem capacity_gurvits (hp : Lorentzian (Fintype.card I) p) :
    capacity p * (Nat.factorial (Fintype.card I) : ℝ) /
      (Fintype.card I : ℝ)^(Fintype.card I) ≤ p (univ : Finset I).val := by
  let S : Set ℝ := {r | ∃ x : Vec I, (∀ i, 0 < x i) ∧
    r = eval p (Fintype.card I) x / (∏ i, x i)}
  have hn : S.Nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  have hb : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (div_nonneg (diag_nonneg hp.nn _ (fun i => (hx i).le))
      (Nat.cast_nonneg _)) (prod_pos fun i _ => hx i).le
  apply lorentzian_gurvits hp (le_csInf hn hb)
  intro x hx
  apply (le_div_iff₀ (prod_pos fun i _ => hx i)).mp
  exact csInf_le (show BddBelow S from ⟨0, hb⟩) ⟨x, hx, rfl⟩

end LorentzianMatroidExpansion.Capacity
