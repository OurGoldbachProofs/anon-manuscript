import AlgebraicLifting.Intersection.FaceLine
import AlgebraicLifting.Intersection.FaceSimple

/-! # Face nondegeneracy allows a multiple torus root

The endpoint criterion controls escape, while the Jacobian controls
the distinction between length and the number of distinct roots. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume

def axisInterval (n : ℕ) : MixedVolume.Poly (Fin 1) :=
  ⟨{fun _ => 0, fun _ => n},by simp⟩

theorem axisInterval_body (n : ℕ) : (axisInterval n).body = lineBox 0 n := by
  apply line_box_of_bounds _ (Nat.zero_le _) (by simp [axisInterval]) (by simp [axisInterval])
  intro v hv
  simp only [axisInterval, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl|rfl <;> simp

theorem power_root (K : Type) [Field K] (n : ℕ) (hn : 1 < n) :
    let p := (X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) K) ^ n
    let f : Fin 1 → MvPolynomial (Fin 1) K := fun _ => p
    p ∈ slice K (axisInterval n).body ∧
      BernsteinCondition (fun _ => axisInterval n) f ∧
      {x | TorusZero f x} = {1} ∧
      IsIsolatedZero f 1 ∧
      MixedVolume.multiplicity f 1 = n ∧
      (Matrix.of fun i j => eval (1 : Fin 1 → K) (pderiv j (f i))).det = 0 ∧
      mixedVolume (fun _ : Fin 1 => (axisInterval n).body) = (n : ℝ) := by
  intro p f
  let q := (Polynomial.X - Polynomial.C (1 : K)) ^ n
  have hq : lineEquiv K p = q := by
    unfold p q
    rw [map_pow,map_sub,map_one, map_one]
    simp [lineEquiv]
  have hm : q.Monic := (Polynomial.monic_X_sub_C _).pow n
  have hd : q.natDegree = n := by
    unfold q
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have hp : p ≠ 0 := (map_ne_zero_iff _ (lineEquiv K).injective).mp (hq.symm ▸ hm.ne_zero)
  have hn0 : n ≠ 0 := by omega
  have hz : eval (1 : Fin 1 → K) p = 0 := by simp [p,zero_pow hn0]
  obtain ⟨hi,hl⟩ := line_multiplicity p hp 1 hz
  rw [hq] at hl
  refine ⟨?_, ?_, ?_, hi, hl.trans (Polynomial.rootMultiplicity_X_sub_C_pow (1 : K) n), ?_, ?_⟩
  · rw [mem_slice]
    intro d h
    have he : p = (lineEquiv K).symm q := by rw [← hq,AlgEquiv.symm_apply_apply]
    rw [mem_support_iff, he, lineEquiv, coeff_uniqueAlgEquiv_symm] at h
    rw [axisInterval_body,line_box_mem]
    exact ⟨Nat.cast_le.mpr (Nat.zero_le _),
      Nat.cast_le.mpr ((Polynomial.le_natDegree_of_ne_zero h).trans_eq hd)⟩
  · rw [line_condition_iff (Nat.zero_le _) (axisInterval_body n), hq]
    constructor
    · rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [q]
    exact (show q.coeff n = 1 by simpa only [hd] using hm.coeff_natDegree).trans_ne one_ne_zero
  · ext x
    constructor
    · intro hx
      have h : x 0 - 1 = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n)
        simpa only [f,p,map_pow,map_sub,map_one,eval_X] using hx.2 0
      exact funext fun i => (congrArg x (Subsingleton.elim i 0)).trans (sub_eq_zero.mp h)
    rintro (rfl : x = 1)
    exact ⟨fun _ => one_ne_zero,fun _ => hz⟩
  · rw [Matrix.det_fin_one, Matrix.of_apply]
    unfold f p
    rw [pderiv_pow,map_mul,map_mul,map_pow,map_sub,eval_X,map_one,Pi.one_apply,
      sub_self,zero_pow (show n - 1 ≠ 0 by omega),mul_zero,zero_mul]
  rw [line_volume _ (Nat.zero_le _) (axisInterval_body n),Nat.sub_zero]

/-- The characteristic-zero hypothesis by itself cannot replace
simplicity in the equality for distinct points. -/
theorem complex_double_root :
    let P : Fin 1 → MixedVolume.Poly (Fin 1) := fun _ => axisInterval 2
    let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => (X 0 - 1) ^ 2
    (∀ i, f i ∈ slice ℂ (P i).body) ∧ BernsteinCondition P f ∧
      {x | TorusZero f x}.ncard = 1 ∧ IsIsolatedZero f 1 ∧ MixedVolume.multiplicity f 1 = 2 ∧
      mixedVolume (fun i => (P i).body) = 2 := by
  intro P f
  obtain ⟨hs,hc,he,hi,hl,_,hv⟩ := power_root ℂ 2 (by decide)
  exact ⟨fun _ => hs, hc, (congrArg Set.ncard he).trans (Set.ncard_singleton _), hi, hl,
    hv.trans (by norm_num)⟩

end AlgebraicLifting.Intersection
