import AlgebraicLifting.HStar.ReeveFrame

/-! The Reeve family. The final spatial coordinate gives a complete
residue system in the closed simplex's fundamental box. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

namespace Reeve

variable {r : ℕ}

def point (j : Fin (r+1)) : Grid (Fin 3) :=
  if j = 0 then 0 else (2,![1,1,(j.val : ℤ)])

theorem point_last (j : Fin (r+1)) : (point j).2 2 = j.val := by
  by_cases hj : j = 0 <;> simp [point,hj]

theorem point_mem (j : Fin (r+1)) (i : Fin 4) :
    window 1 (coordinates (r+1) (castGrid (point j)) i) := by
  rw [window_one]
  by_cases hj : j = 0
  · fin_cases i <;> simp [point,hj,coordinates,castGrid,embedGrid]
  have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have ha : (0 : ℝ) < (j.val : ℝ) / (r+1) := by positivity
  have hb : (j.val : ℝ) / (r+1) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast j.isLt)
  fin_cases i <;> simp [point,hj,coordinates,castGrid,embedGrid] <;> constructor <;> linarith

def representative (j : Fin (r+1)) : Points (Nat.succ_pos r) :=
  ⟨point j,point_mem j⟩

theorem bijective : Function.Bijective (representative (r := r)) := by
  constructor
  · intro j k h
    have e : (point j).2 2 = (point k).2 2 :=
      congrArg (fun y => y.val.2 2) h
    rw [point_last,point_last] at e
    exact Fin.ext (Int.ofNat_inj.mp e)
  intro p
  have h := window_one.mp (p.property 3)
  change 0 ≤ (p.val.2 2 : ℝ) / ((r+1 : ℕ) : ℝ) ∧
    (p.val.2 2 : ℝ) / ((r+1 : ℕ) : ℝ) < 1 at h
  have hr : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  have hn : 0 ≤ p.val.2 2 := by
    have h' := (le_div_iff₀ hr).mp h.1
    rw [zero_mul] at h'
    exact_mod_cast h'
  have hu : p.val.2 2 < (r+1 : ℤ) := by exact_mod_cast (div_lt_one hr).mp h.2
  let j : Fin (r+1) := ⟨(p.val.2 2).toNat,by omega⟩
  refine ⟨j,last_injective _ _ _ ?_⟩
  exact (point_last j).trans (Int.toNat_of_nonneg hn)

/-- All nonzero residue classes have height two. -/
theorem numerator (r : ℕ) :
    (frame (Nat.succ_pos r)).numerator (fun _ => 1) = 1 + C (r : ℝ) * X^2 := by
  rw [Frame.numerator]
  let e := Equiv.ofBijective _ (bijective (r := r))
  rw [← Equiv.sum_comp e]
  change (∑ j : Fin (r+1), (X : ℝ[X]) ^ (point j).1.toNat) = _
  rw [Fin.sum_univ_succ]
  simp [point,nsmul_eq_mul]

end Reeve

theorem reeve_hStar {r : ℕ} (hr : 0 < r) :
    hStar (reeve r) = 1 + C ((r : ℝ) - 1) * X^2 := by
  rcases r with _|r
  · omega
  change hStar (Reeve.frame (Nat.succ_pos r)).simplex = _
  rw [simplex_numerator,Reeve.numerator,Nat.cast_succ,add_sub_cancel_right]

theorem reeve_valley {r : ℕ} (hr : 2 ≤ r) :
    (hStar (reeve r)).coeff 0 = 1 ∧ (hStar (reeve r)).coeff 1 = 0 ∧
    (hStar (reeve r)).coeff 2 = (r : ℝ) - 1 ∧ (hStar (reeve r)).coeff 3 = 0 := by
  rw [reeve_hStar (by omega)]
  simp only [Polynomial.coeff_add,Polynomial.coeff_one,coeff_C_mul,coeff_X_pow]
  norm_num

theorem reeve_not_unimodal {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ k : ℕ, MonotoneOn (hStar (reeve r)).coeff (Set.Iic k) ∧
      AntitoneOn (hStar (reeve r)).coeff (Set.Ici k) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := reeve_valley hr
  rintro ⟨k,hk,ha⟩
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · have h := ha (show 1 ∈ Set.Ici (0 : ℕ) from Nat.zero_le _) (show 2 ∈ Set.Ici (0 : ℕ) from Nat.zero_le _) (by decide)
    rw [h₂,h₁] at h
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h := hk (show 0 ∈ Set.Iic k from Nat.zero_le _ ) (show 1 ∈ Set.Iic k from hp) (Nat.zero_le _)
  rw [h₀,h₁] at h
  exact one_pos.not_ge h

end AlgebraicLifting.HStar
