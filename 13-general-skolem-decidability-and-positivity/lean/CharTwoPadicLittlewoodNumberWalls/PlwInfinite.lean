module

public import CharTwoPadicLittlewoodNumberWalls.PlwSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*}

variable {S T : ℕ → K} {d : ℕ}

/-- Only the last entry can differ. -/
theorem hankel_congr {n : ℕ} (h : ∀ i < 2*n-1, S i = T i) :
    Hankel S n = Hankel T n := by
  ext i j
  exact h _ (by omega)

variable [Field K]

theorem null_last (h : (Hankel S d).det ≠ 0)
    {x : Fin (d+1) → K} (hx : x ≠ 0) (hz : ∀ i < d+1, coeff S x i = 0) :
    x (Fin.last d) ≠ 0 := by
  obtain ⟨a, ha, hx', _⟩ := last_support (by omega) h hx hz
  rwa [show Fin.last d = a by ext; simp; omega]

/-- Two continuations with a singular next minor have the same last symbol.
This uses symmetry, so no polynomial root-counting argument is needed. -/
theorem unique_failure (he : ∀ i < 2*d, S i = T i)
    (h : (Hankel S d).det ≠ 0) (hs : (Hankel S (d+1)).det = 0)
    (ht : (Hankel T (d+1)).det = 0) : S (2*d) = T (2*d) := by
  have ht' : (Hankel T d).det ≠ 0 := by
    rw [← hankel_congr (S := S) (fun i hi => he i (by omega))]
    exact h
  obtain ⟨x,hx,hxz⟩ := hankel_zero.mp hs
  obtain ⟨y,hy,hyz⟩ := hankel_zero.mp ht
  have xl := null_last h hx hxz
  have yl := null_last ht' hy hyz
  have e := coeff_comm (S := S) x y 0
  simp only [Nat.zero_add, hxz _ (Fin.isLt _), zero_mul, Finset.sum_const_zero] at e
  have ey (i : Fin d) : coeff S y i.val = 0 := by
    rw [← hyz i.val (by omega)]
    exact Finset.sum_congr rfl fun j _ => by rw [he _ (by omega)]
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.val_castSucc, ey, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.val_last] at e
  have hys := (mul_eq_zero.mp e.symm).resolve_right xl
  have hc : coeff S y d = coeff T y d := hys.trans (hyz d (by omega)).symm
  unfold coeff at hc
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j => T (d+j.val)*y j)] at hc
  have pre : (∑ j : Fin d, S (d+j.castSucc.val)*y j.castSucc) =
      (∑ j : Fin d, T (d+j.castSucc.val)*y j.castSucc) :=
    Finset.sum_congr rfl fun j _ => by rw [he _ (by simp; omega)]
  rw [pre, add_right_inj, Fin.val_last, ← two_mul] at hc
  exact mul_right_cancel₀ yl hc

def Good (n : ℕ) (S : ℕ → K) : Prop :=
  ∀ s d : ℕ, s + 2*d < n → (Hankel (fun i => S (s+i)) (d+1)).det ≠ 0

theorem good_step [Infinite K] {n : ℕ} (hg : Good n S) :
    ∃ T : ℕ → K, Good (n+1) T ∧ ∀ i < n, T i = S i := by
  classical
  let E (b : K) := Function.update S n b
  have ep (b : K) (i : ℕ) (hi : i < n) : E b i = S i :=
    Function.update_of_ne hi.ne b S
  let F (s : ℕ) (b : K) := fun i => E b (s+i)
  let fail (d : ℕ) (b : K) := (Hankel (F (n-2*d) b) (d+1)).det = 0
  let forbidden (d : ℕ) := if h : ∃ b, fail d b then h.choose else 0
  obtain ⟨b,hb⟩ := ((Finset.range (n+1)).image forbidden).exists_notMem
  refine ⟨E b, ?_, ep b⟩
  intro s d hn
  change (Hankel (F s b) (d+1)).det ≠ 0
  by_cases lt : s + 2*d < n
  · rw [hankel_congr (T := fun i => S (s+i)) (fun i hi => ep b _ (by omega))]
    exact hg s d lt
  have eq : s+2*d = n := by omega
  have es : n-2*d = s := by omega
  have h0 : (Hankel (F s b) d).det ≠ 0 := by
    cases d with
    | zero => simp [Hankel]
    | succ k =>
      rw [hankel_congr (T := fun i => S (s+i)) (fun i hi => ep b _ (by omega))]
      exact hg s k (by omega)
  intro hz
  have hf : ∃ c, fail d c := ⟨b, by unfold fail; rw [es]; exact hz⟩
  have h' : fail d (forbidden d) := by
    simp only [forbidden, dite_eq_left hf]
    exact hf.choose_spec
  unfold fail at h'
  rw [es] at h'
  have same (i : ℕ) (hi : i < 2*d) : F s b i = F s (forbidden d) i :=
    (ep b _ (by omega : s+i < n)).trans (ep _ _ (by omega)).symm
  have result := unique_failure same h0 hz h'
  simp only [F, E, eq, Function.update_self] at result
  exact hb (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), result.symm⟩)

noncomputable def prefixes (K : Type*) [Field K] [Infinite K] :
    (n : ℕ) → {S : ℕ → K // Good n S}
  | 0 => ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | n+1 => ⟨(good_step (prefixes K n).property).choose,
              (good_step (prefixes K n).property).choose_spec.1⟩

variable [Infinite K]

theorem prefix_consistent (i n : ℕ) (hi : i < n) :
    (prefixes K n).val i = (prefixes K (i+1)).val i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = i
    · rw [eq]
    exact ((good_step (prefixes K n).property).choose_spec.2 i (by omega)).trans
      (ih (by omega))

/-- Every shift has every leading Hankel determinant nonzero. -/
theorem infinite_perfect (K : Type*) [Field K] [Infinite K] :
    ∃ S : ℕ → K, ∀ s d : ℕ, (Hankel (fun i => S (s+i)) (d+1)).det ≠ 0 := by
  refine ⟨fun i => (prefixes K (i+1)).val i, fun s d => ?_⟩
  let n := s+2*d+1
  have hn := (prefixes K n).property s d (by unfold n; omega)
  rw [hankel_congr (T := fun i => (prefixes K n).val (s+i))
    (fun i hi => (prefix_consistent _ _ (by unfold n; omega)).symm)]
  exact hn

theorem infinite_counterexample (K : Type*) [Field K] [Infinite K] :
    ∃ S : ℕ → K, Bounded S 1 := by
  obtain ⟨S,h⟩ := infinite_perfect K
  refine ⟨S, bounded_iff_no_bad.mpr fun s d hb => h s d ?_⟩
  exact hankel_zero.mpr hb

end Plw
