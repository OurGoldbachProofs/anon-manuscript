import DigitGuard
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 9000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 2200000

noncomputable section
namespace StripSound
open Polynomial PackedIntervals DigitGuard Finset

def lin (a b : ℕ) : ℤ[X] := C (a:ℤ) + C (b:ℤ)*X
def draw (a b c d : ℕ) : List ℤ → ℤ[X]
  | [] => 0
  | z::r => C z*lin c d ^ r.length + lin a b*draw a b c d r

def value (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | z::r => z+x*value x r

def upper (p : List ℤ) (a b c d : ℕ) :=
  PackedIntervals.homogenize (↑(a+b:ℕ)) (↑(c+d:ℕ)) (p.map (fun v => (v.natAbs:ℤ)))

theorem linearBound (a b : ℕ) (p : ℤ[X]) (u : ℤ) (h : ∀ i, |p.coeff i| ≤ u)
    (i : ℕ) : |(lin a b*p).coeff i| ≤ ((a:ℤ)+b)*u := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg a),abs_of_nonneg (Int.natCast_nonneg b)]
  refine add_le_add (mul_le_mul_of_nonneg_left (h i) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  cases i with
  | zero => simp only [coeff_X_mul_zero,abs_zero]; exact (abs_nonneg _).trans (h 0)
  | succ j => rw [coeff_X_mul]; exact h j

theorem powerBound (a b n i : ℕ) : |((lin a b)^n).coeff i| ≤ ((a:ℤ)+b)^n := by
  induction n generalizing i with
  | zero => simp [coeff_one]; split <;> simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact linearBound _ _ _ _ ih i

theorem estimate (p : List ℤ) (a b c d i : ℕ) :
    |(draw a b c d p).coeff i| ≤ upper p a b c d := by
  induction p generalizing i with
  | nil => simp [upper,PackedIntervals.homogenize,draw]
  | cons z r ih =>
    rw [draw,coeff_add]
    apply (abs_add_le ..).trans
    simp only [upper,List.map_cons,PackedIntervals.homogenize,List.length_map,Nat.cast_add,Int.natCast_natAbs,
      coeff_C_mul,abs_mul]
    have H := linearBound a b _ _ ih i
    simp only [upper,Nat.cast_add,Int.natCast_natAbs] at H
    exact add_le_add (mul_le_mul_of_nonneg_left (powerBound c d r.length i) (abs_nonneg z))
      H

theorem linDegree (a b : ℕ) : (lin a b).natDegree ≤ 1 := by
  apply (natDegree_add_le ..).trans
  simp only [natDegree_C,zero_le, max_eq_right]
  exact (natDegree_C_mul_le ..).trans natDegree_X.le

theorem degreeBound (p : List ℤ) (a b c d : ℕ) (h : p ≠ []) :
    (draw a b c d p).natDegree < p.length := by
  induction p with
  | nil => contradiction
  | cons z r ih =>
    rw [draw,List.length_cons]
    apply Nat.lt_succ_of_le
    apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_C_mul_le ..).trans ?_) ?_
    · rw [natDegree_pow]
      simpa using Nat.mul_le_mul_left r.length (linDegree c d)
    by_cases e : r = []
    · simp [e,draw]
    exact natDegree_mul_le.trans (by have := linDegree a b; have := ih e; omega)

theorem packed (p : List ℤ) (a b c d : ℕ) :
    (draw a b c d p).eval (↑radix) = PackedIntervals.homogenize (↑(a+b*radix:ℕ)) (↑(c+d*radix:ℕ)) p := by
  induction p with
  | nil => simp [draw,PackedIntervals.homogenize]
  | cons z r ih => simp only [draw,PackedIntervals.homogenize,eval_add,eval_mul,eval_C,eval_pow,lin,eval_X,
      Nat.cast_add,Nat.cast_mul,ih]

theorem nonneg (p : List ℤ) (a b c d : ℕ) (hc : check p a b c d = true)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (draw a b c d p).eval₂ (Int.castRingHom ℝ) t := by
  by_cases hp : p = []
  · simp [hp,draw]
  have hd := degreeBound p a b c d hp
  have h : (upper p a b c d).toNat < bias ∧
      ((draw a b c d p).eval (↑radix) + (flags p.length:ℤ)).toNat &&& flags p.length = flags p.length := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    rw [packed]
    exact hc
  rw [Polynomial.eval_eq_sum_range' hd] at h
  rw [Polynomial.eval₂_eq_sum_range' _ hd]
  refine sum_nonneg fun i hi => mul_nonneg ?_ (pow_nonneg ht _)
  have hh : upper p a b c d < (bias:ℤ) := by omega
  have he := sign _ (draw a b c d p).coeff (fun j _ => (estimate p a b c d j).trans_lt hh)
    h.2 i (mem_range.mp hi)
  simp only [Int.coe_castRingHom]
  exact_mod_cast he

theorem changeOfVariable (p : List ℤ) (a b c d : ℕ) (t : ℝ)
    (h : 0 < (c:ℝ)+d*t) :
    (draw a b c d p).eval₂ (Int.castRingHom ℝ) t =
      ((c:ℝ)+d*t)^(p.length-1)*value ((a+b*t)/(c+d*t)) p := by
  induction p with
  | nil => simp [draw,value]
  | cons z r ih =>
    simp only [draw,lin,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_X,Polynomial.eval₂_pow,Int.coe_castRingHom,Int.cast_natCast,ih,
      List.length_cons,Nat.add_sub_cancel,value]
    cases r with
    | nil => simp [value]
    | cons y s =>
      rw [List.length_cons,Nat.add_sub_cancel,pow_succ]
      field_simp

theorem onChart (p : List ℤ) (a b c d : ℕ) (hc : check p a b c d = true)
    (t : ℝ) (ht : 0 ≤ t) (h : 0 < (c:ℝ)+d*t) :
    0 ≤ value ((a+b*t)/(c+d*t)) p := by
  have e := nonneg _ _ _ _ _ hc t ht
  rw [changeOfVariable _ _ _ _ _ _ h] at e
  exact nonneg_of_mul_nonneg_right e (by positivity)

theorem cover (p : List ℤ) (den r a : ℕ) (cuts : List ℕ)
    (h : pieces p den r a cuts = true) (hd : 0 < den) (x : ℝ)
    (hl : a ≤ x*den) (hu : x*den < r) : 0 ≤ value x p := by
  induction cuts generalizing a with
  | nil =>
    simp only [pieces,beq_iff_eq] at h
    rw [h] at hl
    linarith
  | cons b cuts ih =>
    obtain ⟨_,hc,hs⟩ := PackedIntervals.split _ _ _ _ _ _ h
    rcases lt_or_ge (x*den) (b:ℝ) with hb|hb
    · let t := (x*den-a)/(b-x*den)
      have h1 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb.le)
      have h2 : 0 < (den:ℝ)+den*t := by positivity
      have e := onChart _ _ _ _ _ hc t h1 h2
      rw [show ((a:ℝ)+b*t)/(den+den*t) = x by
        rw [div_eq_iff h2.ne']; unfold t; field_simp; ring] at e
      exact e
    · exact ih b hs hb

theorem bandSound (p : List ℤ) (l h s : ℕ) (cuts : List ℕ) (x : ℝ)
    (hb : band p l h s cuts = true) (hl : l ≤ 100*x) (hh : h = 0 ∨ 100*x < h) :
    0 ≤ value x p := by
  by_cases he : h = 0
  · simp only [band,he,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hb
    rw [hb.1] at hl
    norm_num at hl
    have e := onChart _ _ _ _ _ hb.2 (x-85) (by linarith) (by norm_num)
    simpa using e
  simp only [band,he,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hb
  refine cover _ _ _ _ _ hb.2 (by have := hb.1.1; positivity) x ?_ ?_
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) s)]
  · push_cast
    linarith only [mul_lt_mul_of_pos_right (hh.resolve_left he) (by exact_mod_cast hb.1.1 : (0:ℝ) < s)]
end StripSound

#print axioms StripSound.linearBound
#print axioms StripSound.powerBound
#print axioms StripSound.estimate
#print axioms StripSound.linDegree
#print axioms StripSound.degreeBound
#print axioms StripSound.packed
#print axioms StripSound.nonneg
#print axioms StripSound.changeOfVariable
#print axioms StripSound.onChart
#print axioms StripSound.cover
#print axioms StripSound.bandSound
