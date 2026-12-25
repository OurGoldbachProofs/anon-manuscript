import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


namespace Hankel
variable {K : Type} [Field K] (s : ℕ → K)

def H (m n : ℕ) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => s (i.val+j.val)

/-- The first L+1 columns yield a nonzero recurrence mask. -/
theorem mask (m n L : ℕ) (hn : L < n) (hr : (H s m n).rank ≤ L) :
    ∃ c : Fin (L+1) → K, (∃ i, c i ≠ 0) ∧
      ∀ u < m, ∑ i, c i * s (u+i.val) = 0 := by
  have hd : ¬ LinearIndependent K (H s m (L+1)).col := by
    intro hi
    have hb : (H s m (L+1)).rank ≤ L :=
      ((H s m n).rank_submatrix_le id (Fin.castLE hn)).trans hr
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hi,Fintype.card_fin] at hb
    omega
  obtain ⟨c,hc,ht⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨c,ht,fun u hu => ?_⟩
  have hh := congrFun hc ⟨u,hu⟩
  simp only [Matrix.col,H,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  exact hh

/-- If deleting the last row preserves rank, a relation shifts through the full box. -/
theorem propagate (m n L : ℕ)
    (he : (H s (m+1) n).rank ≤ (H s m n).rank)
    (c : Fin (L+1) → K) (hc : ∀ u < m+1, ∑ i, c i * s (u+i.val) = 0) :
    ∀ t, t+L < n → ∀ u < m+1, ∑ i, c i * s (u+t+i.val) = 0 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row] at he
  have hs : Submodule.span K (Set.range (H s m n).row) =
      Submodule.span K (Set.range (H s (m+1) n).row) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) he
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,rfl⟩
  intro t
  induction t with
  | zero => simpa using fun (_ : L < n) => hc
  | succ t ih =>
    intro ht u hu
    let f : Fin (L+1) → Fin n := fun i => ⟨t+1+i.val, by omega⟩
    have aux (v : Fin n → K) (hv : v ∈ Submodule.span K (Set.range (H s m n).row)) :
        ∑ i, c i * v (f i) = 0 := by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        have ha := ih (by omega) (j.val+1) (by omega)
        refine Eq.trans (sum_congr rfl fun i _ => ?_) ha
        change c i * s (j.val+(t+1+i.val)) = _
        rw [show j.val+(t+1+i.val) = j.val+1+t+i.val by omega]
      | zero => simp
      | add x y _ _ h₁ h₂ => simp [mul_add,sum_add_distrib,h₁,h₂]
      | smul a x _ h₁ =>
        simp only [Pi.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (c _) a,← mul_sum,h₁,mul_zero]
    have hh := aux ((H s (m+1) n).row ⟨u,hu⟩)
      (hs.symm ▸ Submodule.subset_span (Set.mem_range_self _))
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
    change c i * s (u+t.succ+i.val) = c i * s (u+(t+1+i.val))
    rw [add_assoc]

theorem trimmedMask (m n L : ℕ) (hn : L < n) (hr : (H s m n).rank ≤ L) :
    ∃ j ≤ L, ∃ c : Fin (j+1) → K, c (Fin.last j) ≠ 0 ∧
      ∀ u < m, ∑ i, c i * s (u+i.val) = 0 := by
  classical
  let P := fun j => ∃ c : Fin (j+1) → K, (∃ i, c i ≠ 0) ∧
    ∀ u < m, ∑ i, c i * s (u+i.val) = 0
  have hp : P L := mask s m n L hn hr
  have hex : ∃ j, P j := ⟨L,hp⟩
  let k := Nat.find hex
  obtain ⟨c,⟨i,hi⟩,hs⟩ := show P k from Nat.find_spec hex
  refine ⟨k,Nat.find_min' hex hp,c,?_,hs⟩
  have hmin : ∀ l < k, ¬ P l := fun l hl => Nat.find_min hex hl
  generalize k = r at c i hi hs hmin ⊢
  intro hz
  cases r with
  | zero =>
    rw [show i = Fin.last 0 by omega] at hi
    exact hi hz
  | succ r =>
    apply hmin r (by omega)
    refine ⟨fun j => c j.castSucc,?_,?_⟩
    · cases i using Fin.lastCases with
      | last => exact (hi hz).elim
      | cast j => exact ⟨j,hi⟩
    · intro u hu
      have he := hs u hu
      rw [Fin.sum_univ_castSucc,hz,zero_mul,add_zero] at he
      exact he

theorem recurrence (m n L : ℕ) (hm : L < m) (hn : L < n) (hr : (H s m n).rank ≤ L) :
    ∃ j ≤ L, ∃ c : Fin (j+1) → K, c (Fin.last j) ≠ 0 ∧
      ∀ u, u+j+L+1 < m+n → ∑ i, c i * s (u+i.val) = 0 := by
  induction m generalizing L with
  | zero => omega
  | succ m ih =>
    by_cases hd : (H s m n).rank < L
    · obtain ⟨j,hj,c,hc,hs⟩ := ih (L-1) (by omega) (by omega) (by omega)
      exact ⟨j,by omega,c,hc,fun u hu => hs u (by omega)⟩
    obtain ⟨j,hj,c,hc,hs⟩ := trimmedMask s (m+1) n L hn hr
    have hp := propagate s m n j (by omega) c hs
    refine ⟨j,hj,c,hc,fun u hu => ?_⟩
    have hh := hp (u-m) (by omega) (min u m) (by omega)
    rwa [show min u m + (u-m) = u by omega] at hh

theorem antiTriangular (r : ℕ) (hz : ∀ i < r-1, s i = 0) (hd : s (r-1) ≠ 0) :
    (H s r r).rank = r := by
  let M := (H s r r).submatrix Fin.rev id
  have ht : M.IsUpperTriangular := by
    intro i j h
    change s (i.rev.val+j.val) = 0
    apply hz
    change j < i at h
    simp only [Fin.val_rev]
    omega
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_isUpperTriangular ht,isUnit_iff_ne_zero]
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    change s (i.rev.val+i.val) ≠ 0
    rwa [Fin.val_rev,show r - (i.val+1)+i.val = r-1 by omega]
  have hr := (H s r r).rank_submatrix_le Fin.rev id
  change M.rank ≤ _ at hr
  rw [M.rank_of_isUnit hu,Fintype.card_fin] at hr
  exact le_antisymm (by simpa using (H s r r).rank_le_card_width) hr

/-- A rational power series witness. Q(0) is nonzero, and Q*S-P vanishes
through the last retained coefficient. Multiplication by T^j after inversion
of the variable gives a proper fraction in T. -/
theorem rationalPrefix (m n L : ℕ) (hm : L < m) (hn : L < n)
    (hr : (H s m n).rank ≤ L) :
    ∃ j ≤ L, ∃ P Q : Polynomial K, Q.coeff 0 ≠ 0 ∧ Q.natDegree ≤ j ∧
      (∀ i ≥ j, P.coeff i = 0) ∧
      ∀ k < m+n-1-L, PowerSeries.coeff k ((Q : PowerSeries K) * PowerSeries.mk s) =
        P.coeff k := by
  classical
  obtain ⟨j,hj,c,hc,hs⟩ := recurrence s m n L hm hn hr
  let a := fun i : ℕ => if h : i < j+1 then c ⟨i,h⟩ else 0
  have ha : a j ≠ 0 := by
    dsimp only [a]
    simp only [Nat.lt_succ_self,↓reduceDIte]
    exact hc
  have hjrel (u : ℕ) (hu : u+j+L+1 < m+n) : ∑ i ∈ range (j+1), a i * s (u+i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * s (u+i))]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hs u hu)
    simp only [a,i.isLt,↓reduceDIte]
  let Q := PowerSeries.trunc (j+1) (PowerSeries.mk (fun v => a (j-v)))
  let w := (Q : PowerSeries K) * PowerSeries.mk s
  refine ⟨j,by omega,PowerSeries.trunc j w,Q,?_,?_,?_,?_⟩
  · simpa [Q,PowerSeries.coeff_trunc]
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · intro i hi'
    simp [PowerSeries.coeff_trunc,not_lt.mpr hi']
  intro k hk
  rw [PowerSeries.coeff_trunc]
  split
  · rfl
  next hk' =>
    rw [PowerSeries.coeff_mul]
    simp only [Polynomial.coeff_coe,Q,PowerSeries.coeff_trunc,PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j' => (if i < j+1 then a (j-i) else 0) * s j')]
    rw [← sum_subset (range_mono (show j+1 ≤ k.succ by omega)) (by
      intro x _ hx
      simp [show ¬ x < j+1 from fun h => hx (mem_range.mpr h)])]
    rw [← sum_range_reflect]
    refine Eq.trans (sum_congr rfl fun i hi' => ?_) (hjrel (k-j) (by omega))
    have hi'' := mem_range.mp hi'
    dsimp
    rw [ite_eq_left (by omega),show j-(j-i) = i by omega, show k-(j-i) = k-j+i by omega]

end Hankel
end AffineShiftedStrip.Kloosterman
