module
public import InterlacingAndEntropy.MatchingDeletion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset Complex Polynomial
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {v : V}

variable {z : ℂ}

theorem eval_poly {R : Type} [CommRing R] (S : Finset V) (x : R) :
    (poly (R := R) G S).eval x = value G S x := by
  simp [poly, value, term, eval_finsetSum]

theorem map_value {R T : Type} [CommRing R] [CommRing T] (S : Finset V)
    (f : R →+* T) (x : R) : f (value G S x) = value G S (f x) := by
  simp [value, term, map_sum]

def ratio (S : Finset V) (v : V) (z : ℂ) : ℂ :=
  value G S z / value G (S.erase v) z

theorem ratio_eq (hv : v ∈ S) (h : value G (S.erase v) z ≠ 0) :
    ratio G S v z = z - ∑ u ∈ nbr G S v, (ratio G (S.erase v) u z)⁻¹ := by
  unfold ratio
  rw [deletion G hv z, sub_div, mul_div_cancel_right₀ z h]
  simp only [inv_div]
  simp only [div_eq_mul_inv, sum_mul]

theorem adjacent_mem {u : V} (h : v ∈ nbr G S u) : v ∈ S.erase u := by
  obtain ⟨hv,ha⟩ := (mem_nbr G).mp h
  exact Finset.mem_erase.mpr ⟨ha.ne.symm,hv⟩

/-- The quotient maps the open upper half-plane to itself. Its imaginary
part dominates that of the argument, even at multiple real roots. -/
theorem upper (hz : 0 < z.im) (S : Finset V) :
    value G S z ≠ 0 ∧ ∀ v ∈ S, z.im ≤ (ratio G S v z).im := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hi : ∀ v ∈ S, z.im ≤ (ratio G S v z).im := by
      intro v hv
      obtain ⟨hn,hr⟩ := ih _ (erase_ssubset hv)
      rw [ratio_eq G hv hn, sub_im, Complex.im_sum]
      rw [le_sub_iff_add_le, add_le_iff_nonpos_right]
      refine sum_nonpos fun u hu => ?_
      rw [inv_im]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hz.le.trans (hr u (adjacent_mem G hu)))) (normSq_nonneg _)
    refine ⟨?_, hi⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    intro h
    have hh := hz.trans_le (hi v hv)
    simp [ratio,h] at hh

theorem real_roots (h : (poly G S).IsRoot z) : z.im = 0 := by
  rw [IsRoot.def, eval_poly] at h
  rcases lt_trichotomy z.im 0 with hn|hz|hp
  · have hl : 0 < (starRingEnd ℂ z).im := by simpa using hn
    apply False.elim
    apply (upper G hl S).1
    rw [← map_value, h, map_zero]
  · exact hz
  · exact False.elim ((upper G hp S).1 h)

omit [DecidableEq V] in
theorem degree_mono {T : Finset V} (h : T ⊆ S) (v : V) :
    (nbr G T v).card ≤ (nbr G S v).card := by
  apply card_le_card
  intro u hu
  obtain ⟨hm,ha⟩ := (mem_nbr G).mp hu
  exact (mem_nbr G).mpr ⟨h hm,ha⟩

theorem degree_drop {u : V} (hv : v ∈ S) (hu : u ∈ nbr G S v) :
    (nbr G (S.erase v) u).card < (nbr G S u).card := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨hm,he⟩ := (mem_nbr G).mp ha
    exact (mem_nbr G).mpr ⟨mem_of_mem_erase hm,he⟩
  · intro h
    have hn := h ((mem_nbr G).mpr ⟨hv, ((mem_nbr G).mp hu).2.symm⟩)
    exact notMem_erase _ _ ((mem_nbr G).mp hn).1

/-- A free radius parameter separates the first step from all later steps.
After deleting the preceding vertex, the degree drops by at least one. -/
theorem exterior {d : ℕ} {r : ℝ} (hr : 0 < r)
    (h₀ : (d : ℝ) < ‖z‖ * r) (h₁ : ((d - 1 : ℕ) : ℝ) + r^2 < ‖z‖ * r)
    (hd : ∀ v ∈ S, (nbr G S v).card ≤ d) :
    value G S z ≠ 0 ∧ ∀ v ∈ S, (nbr G S v).card < d → r < ‖ratio G S v z‖ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hi : ∀ v ∈ S, ‖z‖ * r ≤
        ‖ratio G S v z‖ * r + ((nbr G S v).card : ℝ) := by
      intro v hv
      obtain ⟨hn,hi⟩ := ih _ (erase_ssubset hv)
        (fun u hu => (degree_mono G (erase_subset v S) u).trans (hd u (mem_of_mem_erase hu)))
      let f := fun u => (ratio G (S.erase v) u z)⁻¹
      have hh : ‖∑ u ∈ nbr G S v, f u‖ * r ≤ ((nbr G S v).card : ℝ) := by
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans ?_
        rw [sum_mul]
        have hu : ∀ u ∈ nbr G S v, ‖f u‖ * r ≤ 1 := by
          intro u hu
          have hm := adjacent_mem G hu
          have hh := hi u hm ((degree_drop G hv hu).trans_le (hd u (mem_of_mem_erase hm)))
          dsimp only [f]
          rw [norm_inv, inv_mul_le_iff₀ (hr.trans hh), mul_one]
          exact hh.le
        simpa using sum_le_sum hu
      rw [ratio_eq G hv hn]
      have hm := mul_le_mul_of_nonneg_right (norm_sub_norm_le z (∑ u ∈ nbr G S v, f u)) hr.le
      rw [sub_mul] at hm
      exact (sub_le_iff_le_add.mp hm).trans (by gcongr)
    constructor
    · rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp
      intro h
      have hvi := hi v hv
      simp [ratio, h] at hvi
      exact h₀.not_ge (hvi.trans (by exact_mod_cast hd v hv))
    · intro v hv hlt
      have hd' : ((nbr G S v).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (nbr G S v).card ≤ d-1 by omega)
      have hv' := hi v hv
      by_contra! hh
      nlinarith [mul_le_mul_of_nonneg_right hh hr.le]

/-- The degree one exception is necessary for a single edge. -/
def radius (d : ℕ) : ℝ :=
  if d ≤ 1 then (d : ℝ) else 2 * Real.sqrt (d - 1 : ℝ)

theorem heilmann_lieb {d : ℕ} (hd : ∀ v ∈ S, (nbr G S v).card ≤ d)
    (h : (poly G S).IsRoot z) : ‖z‖ ≤ radius d := by
  rw [IsRoot.def, eval_poly] at h
  by_contra! hh
  unfold radius at hh
  split at hh
  next hle =>
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl|rfl
    · simp only [Nat.cast_zero] at hh
      refine (exterior G (r := ‖z‖ / 2) (by positivity) ?_ ?_ hd).1 h
      · simp only [Nat.cast_zero]
        positivity
      · norm_num
        nlinarith [sq_pos_of_pos hh]
    · norm_num at hh
      exact (exterior G (r := 1) (by norm_num) (by simpa using hh) (by simpa using hh) hd).1 h
  next hle =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hr : 0 < Real.sqrt (d - 1 : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hs := Real.sq_sqrt (x := (d - 1 : ℝ)) (by linarith)
    have hm := mul_lt_mul_of_pos_right hh hr
    refine (exterior G hr ?_ ?_ hd).1 h
    · nlinarith
    · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      nlinarith

theorem finite_graph [Fintype V] [DecidableRel G.Adj] (h : (poly G univ).IsRoot z) :
    z.im = 0 ∧ z.re ∈ Set.Icc (-radius G.maxDegree) (radius G.maxDegree) := by
  have hd : ∀ v ∈ (univ : Finset V), (nbr G univ v).card ≤ G.maxDegree := by
    intro v _
    have he : nbr G univ v = G.neighborFinset v := by
      ext u
      simp [mem_nbr]
    rw [he,G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  exact ⟨real_roots G h, abs_le.mp ((abs_re_le_norm z).trans (heilmann_lieb G hd h))⟩

end InterlacingAndEntropy.Matching
