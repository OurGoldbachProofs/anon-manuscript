module
public import CongruentNumbersAndThetaLifting.TriangleEquivalence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open WeierstrassCurve.Affine

/-- In the coordinate z=1+x/u the roots are 0,1,l. -/
structure Shift (t d u l : ℚ) : Prop where
  unit : u ≠ 0
  choices : l = 2 ∨ l = 4
  middle : 2*d = (2-l)*u
  outer : t^2-d^2 = (l-1)*u^2

def dup (z l : ℚ) := (z^2-l)^2 / (4*z*(z-1)*(z-l))

local notation "v₂" => padicValRat 2

variable {t d u l x y z : ℚ}

theorem shifted_eq (S : Shift t d u l) (h : OnCubic t d x y) (hz : z = 1+x/u) :
    y^2 = u^3*z*(z-1)*(z-l) := by
  have hu := S.unit
  unfold OnCubic at h
  rw [h,S.middle,S.outer,hz]
  field_simp
  ring

theorem shifted_double (S : Shift t d u l) (h : (curve t d).Nonsingular x y)
    (hy : y ≠ 0) (hz : z = 1+x/u) :
    1+(Point.some x y h + Point.some x y h).xRep 0/u = dup z l := by
  have hu := S.unit
  have he := shifted_eq S (affine_eq.mp h.1) hz
  have hx : x = (z-1)*u := by rw [hz]; field_simp; ring
  have gn : u^3*z*(z-1)*(z-l) ≠ 0 := he ▸ pow_ne_zero 2 hy
  have nz : z ≠ 0 := by intro ez; simp [ez] at gn
  have n1 : z-1 ≠ 0 := by intro ez; simp [ez] at gn
  have nl : z-l ≠ 0 := by intro ez; simp [ez] at gn
  rw [doubling_x h hy, S.outer, div_pow, he]
  unfold dup
  conv_lhs => rw [hx]
  field_simp
  ring

theorem val_two : v₂ 2 = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)

theorem val_four : v₂ 4 = 2 := by
  rw [show (4:ℚ) = 2^2 by norm_num, padicValRat.pow]
  norm_num [show padicValRat 2 2 = 1 from val_two]

theorem val_sub {a b : ℚ} (h : a-b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : v₂ a ≠ v₂ b) : v₂ (a-b) = min (v₂ a) (v₂ b) := by
  rw [sub_eq_add_neg]
  simpa only [padicValRat.neg] using padicValRat.add_eq_min (p := 2)
    (show a + -b ≠ 0 by rwa [← sub_eq_add_neg]) ha (neg_ne_zero.mpr hb) (by simpa using e)

theorem val_bound {a b : ℚ} (h : a-b ≠ 0) :
    min (v₂ a) (v₂ b) ≤ v₂ (a-b) := by
  simpa only [padicValRat.neg, sub_eq_add_neg] using
    padicValRat.min_le_padicValRat_add (p := 2) (show a + -b ≠ 0 by rwa [← sub_eq_add_neg])

theorem val_dup (nz : z ≠ 0) (n1 : z-1 ≠ 0) (nl : z-l ≠ 0) (ne : z^2-l ≠ 0) :
    v₂ (dup z l) = 2*v₂ (z^2-l) - (2 + v₂ z + v₂ (z-1) + v₂ (z-l)) := by
  have a := mul_ne_zero (show (4:ℚ) ≠ 0 by norm_num) nz
  have b := mul_ne_zero a n1
  unfold dup
  rw [padicValRat.div (pow_ne_zero _ ne) (mul_ne_zero b nl),
      padicValRat.pow, padicValRat.mul b nl, padicValRat.mul a n1,
      padicValRat.mul (by norm_num : (4:ℚ) ≠ 0) nz, val_four]
  norm_num

theorem escape (hl : l=2 ∨ l=4) (nz : z ≠ 0) (n1 : z-1 ≠ 0) (nl : z-l ≠ 0)
    (he : 2*v₂ z ≠ v₂ l) :
    v₂ (dup z l) < min 0 (v₂ z) := by
  have hv : v₂ l = 1 ∨ v₂ l = 2 := by rcases hl with rfl|rfl; exact .inl val_two; exact .inr val_four
  have hp : v₂ (z^2) = 2*v₂ z := by rw [padicValRat.pow]; norm_num
  have hn : z^2-l ≠ 0 := sub_ne_zero.mpr (fun e => he (hp.symm.trans (congrArg v₂ e)))
  have hl0 : l ≠ 0 := by rcases hl with rfl|rfl <;> norm_num
  rw [val_dup nz n1 nl hn, val_sub hn (pow_ne_zero _ nz) hl0 (by omega), hp]
  have one : v₂ 1 = 0 := padicValRat.one
  have h1 := val_bound n1
  have h2 := val_bound nl
  omega

noncomputable def orbitVal (u : ℚ) (P : (curve t d).Point) : ℤ :=
  match P with
  | .zero => 0
  | .some x _ _ => v₂ (1+x/u)

theorem roots_nonneg (hl : l=2 ∨ l=4) (e : z=0 ∨ z=1 ∨ z=l) : 0 ≤ v₂ z := by
  rcases e with rfl|rfl|rfl
  · exact le_of_eq padicValRat.zero.symm
  · exact le_of_eq padicValRat.one.symm
  · rcases hl with rfl|rfl
    · rw [val_two]; decide
    · rw [val_four]; decide

theorem off_roots (S : Shift t d u l) (h : OnCubic t d x y) (hy : y ≠ 0)
    (hz : z = 1+x/u) : z ≠ 0 ∧ z-1 ≠ 0 ∧ z-l ≠ 0 := by
  have gn : u^3*z*(z-1)*(z-l) ≠ 0 := (shifted_eq S h hz) ▸ pow_ne_zero 2 hy
  exact ⟨fun e => gn (by rw [e]; ring), fun e => gn (by rw [e]; ring),
    fun e => gn (by rw [e]; ring)⟩

theorem orbit_double (S : Shift t d u l) (h : (curve t d).Nonsingular x y)
    (hy : y ≠ 0) (hz : z = 1+x/u) :
    orbitVal u (Point.some x y h + Point.some x y h) = v₂ (dup z l) := by
  rw [← shifted_double S h hy hz]
  have hn : y ≠ (curve t d).negY x y := by
    simp [negY, curve]; intro e; apply hy; linarith
  rw [Point.add_self_of_Y_ne hn]
  rfl

theorem integral_orbit (S : Shift t d u l) {P : (curve t d).Point}
    (ht : IsOfFinAddOrder P) : 0 ≤ orbitVal u P := by
  have hm := AddSubmonoid.mem_multiples P
  obtain ⟨Q,hq,hmin⟩ := Set.exists_min_image _ (orbitVal u) ht.finite_multiples ⟨P,hm⟩
  apply le_trans _ (hmin P hm)
  have step := hmin (Q+Q) ((AddSubmonoid.multiples P).add_mem hq hq)
  cases Q with
  | zero => exact le_rfl
  | some x y h =>
    let z := 1+x/u
    change 0 ≤ v₂ z
    by_contra! hn
    have e := affine_eq.mp h.1
    have hy : y ≠ 0 := by
      intro hy
      have he := (shifted_eq S e (show z = _ from rfl)).symm
      rw [hy] at he
      simp [S.unit, sub_eq_zero] at he
      exact hn.not_ge (roots_nonneg S.choices (by tauto))
    obtain ⟨nz,n1,nl⟩ := off_roots S e hy (show z = _ from rfl)
    have hv : 0 ≤ v₂ l := roots_nonneg S.choices (Or.inr (Or.inr rfl))
    have hd := escape S.choices nz n1 nl (by omega)
    rw [orbit_double S h hy (show z = _ from rfl)] at step
    change v₂ z ≤ _ at step
    omega

theorem torsion_unit (S : Shift t d u l) (h : (curve t d).Nonsingular x y)
    (hy : y ≠ 0) (ht : IsOfFinAddOrder (Point.some x y h)) (hz : z = 1+x/u) :
    l=4 ∧ v₂ z = 1 := by
  obtain ⟨nz,n1,nl⟩ := off_roots S (affine_eq.mp h.1) hy hz
  have hv := integral_orbit S (ht.add ht)
  rw [orbit_double S h hy hz] at hv
  have he : 2*v₂ z = v₂ l := by
    by_contra hn
    have he := escape S.choices nz n1 nl hn
    omega
  rcases S.choices with rfl|rfl
  · rw [val_two] at he; omega
  · rw [val_four] at he; exact ⟨rfl,by omega⟩

#print axioms shifted_eq
#print axioms shifted_double
#print axioms val_two
#print axioms val_four
#print axioms val_sub
#print axioms val_bound
#print axioms val_dup
#print axioms escape
#print axioms roots_nonneg
#print axioms off_roots
#print axioms orbit_double
#print axioms integral_orbit
#print axioms torsion_unit

end CongruentNumbersAndThetaLifting
