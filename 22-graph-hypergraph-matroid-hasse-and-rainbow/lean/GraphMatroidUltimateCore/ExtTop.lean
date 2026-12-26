import GraphMatroidUltimateCore.ExtForget

/-!
Calibration of the top coefficient on the grouped volume element and vanishing
on all shorter words, including arbitrary linear combinations by linearity.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem extSweep_join (a : I → Module.Dual R V) (l : List I)
    (k : List (Module.Dual R V)) (x : ExteriorAlgebra R V) :
    extSweep id (l.map a ++ k) x = extSweep id k (extSweep a l x) := by
  induction l generalizing x with
  | nil => simp [extSweep]
  | cons i l ih => rw [List.map_cons, List.cons_append, extSweep_cons, ih, extSweep_cons, id_eq]

theorem extSweep_map (a : I → Module.Dual R V) (l : List I) (x : ExteriorAlgebra R V) :
    extSweep id (l.map a) x = extSweep a l x := by
  simpa [extSweep] using extSweep_join a l [] x

theorem extSweep_zero_step (a : I → Module.Dual R V) (v : V)
    (l : List I) (hl : l ≠ []) (x : ExteriorAlgebra R V)
    (hx : ∀ k, k.length + 1 = l.length → extSweep a k x = 0) :
    extSweep a l (ι R v * x) = 0 := by
  induction l generalizing x with
  | nil => exact False.elim (hl rfl)
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      have h0 : x = 0 := hx [] rfl
      rw [h0, mul_zero, map_zero]
    rw [extSweep_cons, extCut_gen, map_sub, map_smul, hx l rfl, smul_zero]
    have h1 : ∀ k : List I, k.length + 1 = l.length → extSweep a k (extCut (a i) x) = 0 := by
      intro k hk
      rw [← extSweep_cons, hx (i :: k) (by simp only [List.length_cons, hk])]
    rw [ih h _ h1, sub_zero]

theorem extSweep_short (a : I → Module.Dual R V) (l : List I)
    (w : List V) (h : w.length < l.length) :
    extSweep a l (w.map (ι R)).prod = 0 := by
  induction w generalizing l with
  | nil =>
    cases l with
    | nil => exact False.elim (lt_irrefl _ h)
    | cons i l =>
      rw [List.map_nil, List.prod_nil, extSweep_cons, CliffordAlgebra.contractLeft_one, map_zero]
  | cons v w ih =>
    have hp := Nat.zero_lt_of_lt h
    rw [List.map_cons, List.prod_cons]
    refine extSweep_zero_step a v l (List.ne_nil_of_length_pos hp) _ ?_
    intro k hk
    apply ih
    rw [← hk, List.length_cons] at h
    exact Nat.lt_of_succ_lt_succ h

theorem extSweep_standard_mul (a : I → Module.Dual R V) (v : I → V)
    (h : ∀ i, a i (v i) = 1) (h' : ∀ i j, i ≠ j → a i (v j) = 0)
    (l : List I) (hl : l.Nodup) (x : ExteriorAlgebra R V)
    (hx : ∀ i, extCut (a i) x = 0) :
    extSweep a l ((l.map fun i => ι R (v i)).prod * x) = x := by
  induction l with
  | nil => simp [extSweep]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_assoc, extSweep_cons, extCut_gen, h, one_smul,
      extCut_mul_absent _ _ _ (hx i), extCut_absent a v i l (fun j hj => h' i j (fun e => hi (e ▸ hj))),
      zero_mul, mul_zero, sub_zero, ih hl]

theorem extGrouped_short (R : Type*) [CommRing R] (n : ℕ) (w : List (ExtSpace R n))
    (h : w.length < n + n) : extGrouped R n (w.map (ι R)).prod = 0 := by
  let l := List.finRange n
  have hz := extSweep_short (R := R) (V := ExtSpace R n) id
    (l.map (extRowDual R) ++ l.map (extCoDual R)) w (by simpa [l] using h)
  rw [extSweep_join, extSweep_map] at hz
  rw [extGrouped, LinearMap.comp_apply, extCoVolume, LinearMap.comp_apply, hz, map_zero]

theorem extGrouped_volume (R : Type*) [CommRing R] (n : ℕ) :
    extGrouped R n (ιMulti R n (extRow R) * ιMulti R n (extCo R)) = 1 := by
  have hz : ∀ i, extCut (extRowDual R i) (ιMulti R n (extCo R)) = 0 := by
    intro i
    rw [ιMulti_apply, List.ofFn_eq_map]
    exact extCut_absent (extRowDual R) (extCo R) i _ (fun _ _ => rfl)
  rw [extGrouped, LinearMap.comp_apply, ιMulti_apply, List.ofFn_eq_map,
    extSweep_standard_mul _ _ (extRowDual_same R) (extRowDual_ne R) _
      (List.nodup_finRange n) _ hz, extCoVolume_standard]

/-- Extract a present ordered pair. -/
theorem extForget_pair {n : ℕ} (i : Fin n) (x : ExteriorAlgebra R (ExtSpace R n))
    (ha : extCut (extRowDual R i) x = 0) (hb : extCut (extCoDual R i) x = 0) :
    extForget (extRowDual R i) (extCoDual R i) (ι R (extRow R i) * ι R (extCo R i) * x) = x := by
  rw [extForget, LinearMap.comp_apply, mul_assoc, extCut_gen, extRowDual_same, one_smul,
    extCut_gen, show extRowDual R i (extCo R i) = 0 from rfl, zero_smul, ha, mul_zero, sub_zero,
    mul_zero, sub_zero, extCut_gen, extCoDual_same, one_smul, hb, mul_zero, sub_zero]

/-- A missing member makes the paired contraction zero. -/
theorem extForget_missing (a b : Module.Dual R V) (x : ExteriorAlgebra R V)
    (h : extCut a x = 0 ∨ extCut b x = 0) : extForget a b x = 0 := by
  rw [extForget, LinearMap.comp_apply]
  rcases h with ha | hb
  · rw [ha, map_zero]
  · rw [CliffordAlgebra.contractLeft_comm, hb, map_zero, neg_zero]

end GraphMatroidUltimate
