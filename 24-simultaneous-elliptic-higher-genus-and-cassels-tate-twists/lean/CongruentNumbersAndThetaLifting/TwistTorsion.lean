module
public import CongruentNumbersAndThetaLifting.DyadicOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open WeierstrassCurve.Affine
local notation "v₂" => padicValRat 2

variable {t d u x y z : ℚ}

theorem no_square_three (w : ℚ) : w^2 ≠ 3 := by
  intro h
  have he : IsSquare ((3:ℕ) : ℚ) := ⟨w,by norm_num; rw [← sq, h]⟩
  obtain ⟨a,ha⟩ := Rat.isSquare_natCast_iff.mp he
  by_cases h' : a ≤ 1
  · nlinarith
  · nlinarith

theorem double_not_root (nz : z ≠ 0) (n1 : z-1 ≠ 0) (n4 : z-4 ≠ 0)
    (hn : z^2-4 ≠ 0) : dup z 4 ≠ 0 ∧ dup z 4 ≠ 1 ∧ dup z 4 ≠ 4 := by
  have hd : 4*z*(z-1)*(z-4) ≠ 0 := by exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) nz) n1) n4
  unfold dup
  refine ⟨div_ne_zero (pow_ne_zero _ hn) hd, ?_, ?_⟩
  · intro e
    have f := (div_eq_iff hd).mp e
    have g : ((z-1)^2+3)^2 = 0 := by linear_combination f
    nlinarith [sq_nonneg (z-1)]
  · intro e
    have f := (div_eq_iff hd).mp e
    have g : (z^2-8*z+4)^2 = 0 := by linear_combination f
    apply no_square_three ((z-4)/2)
    have hzero : z^2-8*z+4 = 0 := by simpa using g
    linear_combination 1/4 * hzero

theorem halves_only (S : Shift t d u 4) (h : (curve t d).Nonsingular x y)
    (hy : y ≠ 0) (ht : IsOfFinAddOrder (Point.some x y h)) (hz : z = 1+x/u) :
    z = 2 ∨ z = -2 := by
  have hv := (torsion_unit S h hy ht hz).2
  obtain ⟨nz,n1,n4⟩ := off_roots S (affine_eq.mp h.1) hy hz
  by_cases e : z^2-4 = 0
  · exact eq_or_eq_neg_of_sq_eq_sq _ _ (show z^2 = 2^2 by linarith)
  obtain ⟨na,nb,nc⟩ := double_not_root nz n1 n4 e
  have h₁ := val_sub n1 nz (by norm_num) (by rw [hv,padicValRat.one]; decide)
  have h₄ := val_sub n4 nz (by norm_num) (by rw [hv,val_four]; decide)
  have hv' : v₂ (dup z 4) ≠ 1 := by
    rw [val_dup nz n1 n4 e, h₁, h₄, hv, val_four, padicValRat.one]
    omega
  have hd := shifted_double S h hy hz
  have he := ht.add ht
  have hh : y ≠ (curve t d).negY x y := by
    simp [negY,curve]; intro e'; apply hy; linarith
  rw [Point.add_self_of_Y_ne hh] at hd he
  generalize_proofs hs at he
  simp only [Point.xRep_some, Matrix.cons_val_zero] at hd
  exfalso
  apply hv'
  refine (torsion_unit S _ ?_ he hd.symm).2
  intro hzero
  have g := shifted_eq S (affine_eq.mp hs.1) hd.symm
  rw [hzero] at g
  have hu := S.unit
  simp [hu,na, sub_eq_zero,nb,nc] at g

theorem y_zero_double (h : (curve t d).Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 :=
  Point.add_self_of_Y_eq (by simp [curve,negY])

theorem y_zero_finite (h : (curve t d).Nonsingular x 0) :
    IsOfFinAddOrder (Point.some x 0 h) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,by rw [two_smul,y_zero_double]⟩

theorem right_torsion (ht : 0 < t) (h : (curve t 0).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔ y = 0 := by
  constructor
  · intro hf
    by_contra hy
    have S : Shift t 0 t 2 := ⟨ht.ne',.inl rfl,by ring,by ring⟩
    have e := (torsion_unit S h hy hf rfl).1
    norm_num at e
  · rintro rfl; exact y_zero_finite h

theorem right_support (ht : 0 < t) (h : (curve t 0).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔ y = 0 ∧ (x = 0 ∨ x = t ∨ x = -t) := by
  rw [right_torsion ht h]
  refine ⟨fun e => ⟨e,?_⟩, And.left⟩
  have g := root_form.mp (affine_eq.mp h.1)
  simp [e,sub_eq_zero,add_eq_zero_iff_eq_neg] at g
  tauto

theorem obtuse_torsion (ht : 0 < t) (h : (curve (2*t) (-t)).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔ y = 0 := by
  refine ⟨fun hf => ?_, by rintro rfl; exact y_zero_finite h⟩
  by_contra hy
  have S : Shift (2*t) (-t) t 4 := ⟨ht.ne',.inr rfl,by ring,by ring⟩
  have g := shifted_eq S (affine_eq.mp h.1) rfl
  rcases halves_only S h hy hf rfl with e|e <;> rw [e] at g <;>
    nlinarith [pow_pos ht 3]

theorem squarefree_unit {n : ℕ} (hn : Squarefree n) {a : ℚ} (he : a^2 = n) : n = 1 := by
  obtain ⟨b,hb⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare (n:ℚ) from
    ⟨a,by rw [← sq, he]⟩)
  have hu := Nat.isUnit_iff.mp (hn b (dvd_of_eq hb.symm))
  rw [hb, hu]

theorem acute_exceptions {n : ℕ} (hn : Squarefree n) (hp : 0 < (n:ℚ))
    (h : (curve (2*n) n).Nonsingular x y) (hy : y ≠ 0)
    (hf : IsOfFinAddOrder (Point.some x y h)) :
    n = 1 ∧ ((x = -1 ∧ y^2 = 4) ∨ (x = 3 ∧ y^2 = 36)) := by
  have S : Shift (2*n) n (-(n:ℚ)) 4 := ⟨neg_ne_zero.mpr hp.ne',.inr rfl,by ring,by ring⟩
  have g := shifted_eq S (affine_eq.mp h.1) rfl
  rcases halves_only S h hy hf rfl with e|e
  · rw [e] at g
    have h1 := squarefree_unit hn (a := y/(2*n)) (by field_simp; linear_combination g)
    rw [h1] at g e
    norm_num at g e
    exact ⟨h1,.inl ⟨by linarith,by linarith⟩⟩
  · rw [e] at g
    have h1 := squarefree_unit hn (a := y/(6*n)) (by field_simp; linear_combination g)
    rw [h1] at g e
    norm_num at g e
    exact ⟨h1,.inr ⟨by linarith,by linarith⟩⟩

theorem exact_order_four (h : (curve 2 1).Nonsingular x y)
    (he : (x = -1 ∧ y^2 = 4) ∨ (x = 3 ∧ y^2 = 36)) :
    addOrderOf (Point.some x y h) = 4 := by
  have hy : y ≠ 0 := by rintro rfl; norm_num at he
  have hn : y ≠ (curve 2 1).negY x y := by
    simp [negY,curve]; intro e; apply hy; linarith
  have hx := doubling_x h hy
  rw [div_pow] at hx
  have eqx : (Point.some x y h + Point.some x y h).xRep 0 = 1 := by
    rw [hx]
    rcases he with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> norm_num
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one, two_smul, Point.add_self_of_Y_ne hn]
    exact Point.some_ne_zero _
  · rw [pow_succ,pow_one,mul_smul,two_smul,two_smul]
    rw [Point.add_self_of_Y_ne hn] at eqx ⊢
    simp only [Point.xRep_some, Matrix.cons_val_zero] at eqx
    have hr : ∀ {X Y : ℚ} (g : (curve 2 1).Nonsingular X Y), X = 1 →
        Point.some X Y g + Point.some X Y g = 0 := by
      intro X Y g h1
      have a := affine_eq.mp g.1
      norm_num [OnCubic, h1] at a
      subst Y
      exact y_zero_double g
    exact hr _ eqx

theorem equilateral_point : ∃ P : (curve 2 1).Point, addOrderOf P = 4 := by
  have h := regular (t:=2) (d:=1) (x:=3) (y:=6) (by norm_num [OnCubic]) (by norm_num)
  exact ⟨_,exact_order_four h (.inr ⟨rfl,by norm_num⟩)⟩

#print axioms no_square_three
#print axioms double_not_root
#print axioms halves_only
#print axioms y_zero_double
#print axioms y_zero_finite
#print axioms right_torsion
#print axioms right_support
#print axioms obtuse_torsion
#print axioms squarefree_unit
#print axioms acute_exceptions
#print axioms exact_order_four
#print axioms equilateral_point

end CongruentNumbersAndThetaLifting
