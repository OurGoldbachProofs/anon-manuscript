module

public import SingmasterPascalAndErdosMoserSystems.SpmPeakFiber
public import SingmasterPascalAndErdosMoserSystems.SpmChartGenus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem complex_peak {d i : ℕ} (hi : i < d-1) :
    (descPochhammer ℂ d).derivative.eval (peak d i : ℂ) = 0 := by
  change (descPochhammer ℂ d).derivative.eval (Complex.ofRealHom (peak d i)) = 0
  rw [← descPochhammer_map Complex.ofRealHom, Polynomial.derivative_map,
    Polynomial.eval_map_apply, peak_derivative hi, map_zero]

theorem curve_at_peaks (k l i j : ℕ) :
    curveEq k l (peak k i) (peak l j) ↔ signedLevel k i = signedLevel l j := by
  rw [signedLevel, signedLevel, div_eq_div_iff (by positivity) (by positivity), curveEq,
    ← descPochhammer_map Complex.ofRealHom, ← descPochhammer_map Complex.ofRealHom]
  change _ * Polynomial.eval (Complex.ofRealHom _) _ =
    _ * Polynomial.eval (Complex.ofRealHom _) _ ↔ _
  rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, mul_comm, mul_comm (k.factorial : ℂ)]
  simp only [Complex.ofRealHom_eq_coe, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_inj]

theorem peak_inj (d : ℕ) : Set.InjOn (fun i => (peak d i : ℂ)) ↑(Finset.range (d-1)) := by
  have s : StrictMonoOn (peak d) ↑(Finset.range (d-1)) := by
    intro i hi j hj hij
    have a : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (peak_open (Finset.mem_range.mp hi)).2.trans_le
      (a.trans (peak_open (Finset.mem_range.mp hj)).1.le)
  exact fun _ hi _ hj e => s.injOn hi hj (Complex.ofReal_injective e)

theorem critical_exhaust {d : ℕ} (hd : 2 ≤ d) {x : ℂ}
    (h : (descPochhammer ℂ d).derivative.eval x = 0) :
    ∃ i < d-1, (peak d i : ℂ) = x := by
  classical
  let p := (descPochhammer ℂ d).derivative
  have deg : p.natDegree = d-1 := by simp [p, Polynomial.natDegree_derivative]
  have hp : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  let g : ℕ → ℂ := fun i => peak d i
  have sub : (Finset.range (d-1)).image g ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact complex_peak (Finset.mem_range.mp hi)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn (peak_inj d), Finset.card_range, ← deg]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have mem : x ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact h
  rw [← eq] at mem
  simpa [g] using mem

theorem smooth_common {k l : ℕ} (h : nonsingular k l) : common k l = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hj,e⟩ := Finset.mem_filter.mp hj
  exact h _ _ ((curve_at_peaks _ _ _ _).mpr e) (complex_peak (Finset.mem_range.mp hi))
    (complex_peak (Finset.mem_range.mp hj))

end Spm
