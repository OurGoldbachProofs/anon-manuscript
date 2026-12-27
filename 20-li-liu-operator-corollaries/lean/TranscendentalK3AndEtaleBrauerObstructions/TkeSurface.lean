import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions

namespace Surface

variable {R : Type*} [CommRing R]

def On (M u v x y z : R) : Prop :=
  u*v = x^2 - M*y^2 ∧ (u+v)*(u+2*v) = x^2 - M*z^2

def Nonzero (u v x y z : R) : Prop :=
  ¬(u = 0 ∧ v = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0)

def Soluble (M : R) : Prop := ∃ u v x y z, On M u v x y z ∧ Nonzero u v x y z

theorem On.map {S : Type*} [CommRing S] {M u v x y z : R}
    (h : On M u v x y z) (φ : R →+* S) : On (φ M) (φ u) (φ v) (φ x) (φ y) (φ z) := by
  constructor
  · simpa only [map_sub,map_mul,map_pow] using congrArg φ h.1
  · simpa only [map_sub,map_mul,map_pow,map_add,map_ofNat] using congrArg φ h.2

theorem On.scale {M u v x y z : R}
    (h : On M u v x y z) (c : R) : On M (c*u) (c*v) (c*x) (c*y) (c*z) := by
  constructor
  · linear_combination c^2 * h.1
  · linear_combination c^2 * h.2

theorem companion : On (65:ℚ) (-7) 8 3 1 0 ∧ Nonzero (-7:ℚ) 8 3 1 0 := by
  norm_num [On,Nonzero]

theorem classic_branch : On (5:ZMod 5) 1 1 1 0 0 ∧ ¬ IsSquare (2 : ZMod 5) := by
  refine ⟨by unfold On; decide +kernel,?_⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [ZMod.exists_sq_eq_two_iff (by decide)]
  decide

def pencil (M l t : R) : Matrix (Fin 5) (Fin 5) R :=
  !![2*l*M,0,0,0,0; 0,2*t*M,0,0,0; 0,0,-2*(l+t),0,0;
     0,0,0,2*t,l+3*t; 0,0,0,l+3*t,4*t]

set_option maxHeartbeats 1600000 in
theorem determinant (M l t : R) :
    (pencil M l t).det = 8*M^2*l*t*(l+t)*((l+3*t)^2 - 8*t^2) := by
  simp [pencil,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply]
  ring

variable {F : Type*} [Field F]

theorem five_roots [CharZero F] {M r : F} (hm : M ≠ 0) (hr : r^2 = 2) :
    (pencil M 1 0).det = 0 ∧
    (∀ s, (pencil M s 1).det = 0 ↔ s = 0 ∨ s = -1 ∨ s = -3+2*r ∨ s = -3-2*r) ∧
    ([0,-1,-3+2*r,-3-2*r] : List F).Nodup := by
  refine ⟨by simp [determinant],?_,?_⟩
  · intro s
    have e : (s+3*1)^2-8*(1:F)^2 = (s-(-3+2*r))*(s-(-3-2*r)) := by
      linear_combination 4 * hr
    rw [determinant,e]
    simp [hm,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    push Not
    norm_num
    repeat' apply And.intro
    all_goals intro h; grind

/-- A vanishing linear combination of the two gradients at a geometric point. -/
theorem jacobian [CharZero F] {M u v x y z : F} (hm : M ≠ 0)
    (h : On M u v x y z) (nz : Nonzero u v x y z)
    (l t : F) (du : l*v + t*(2*u+3*v) = 0) (dv : l*u + t*(3*u+4*v) = 0)
    (dx : (l+t)*x = 0) (dy : l*M*y = 0) (dz : t*M*z = 0) :
    l = 0 ∧ t = 0 := by
  have allzero (a : u = 0) (b : v = 0) (c : x = 0) : False := by
    have f := h.1
    have g := h.2
    simp [a,b,c,hm] at f g
    exact nz ⟨a,b,c,f,g⟩
  by_cases hl : l = 0
  · refine ⟨hl,?_⟩
    by_contra ht
    simp only [hl,zero_mul,zero_add,mul_eq_zero,ht,false_or] at du dv dx
    exact allzero (by linear_combination -4*du+3*dv) (by linear_combination 3*du-2*dv) dx
  by_cases ht : t = 0
  · simp only [ht,zero_mul,add_zero,mul_eq_zero,hl,false_or] at du dv dx
    exact (allzero dv du dx).elim
  have hy := (mul_eq_zero.mp dy).resolve_left (mul_ne_zero hl hm)
  have hz := (mul_eq_zero.mp dz).resolve_left (mul_ne_zero ht hm)
  have f := h.1
  have g := h.2
  simp only [hy,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at f g
  rcases mul_eq_zero.mp dx with e | e
  · have a : t*(u+v) = 0 := by linear_combination (du - v*e)/2
    have b : t*(u+2*v) = 0 := by linear_combination (dv - u*e)/2
    have c := (mul_eq_zero.mp a).resolve_left ht
    have d := (mul_eq_zero.mp b).resolve_left ht
    have hv : v = 0 := by linear_combination d-c
    have hu : u = 0 := by linear_combination 2*c-d
    exact (allzero hu hv (by simpa [hu] using f.symm)).elim
  · rw [e,zero_pow (by decide : 2 ≠ 0)] at f g
    rcases mul_eq_zero.mp f with hu | hv
    · simp [hu] at g
      exact (allzero hu g e).elim
    · simp [hv] at g
      exact (allzero g hv e).elim

theorem chart_coverage {M u v x y z : F} (ns : ¬ IsSquare M)
    (h : On M u v x y z) (nz : Nonzero u v x y z) :
    (u ≠ 0 ∨ v ≠ 0) ∧ (u+v ≠ 0 ∨ u+2*v ≠ 0) := by
  have zero (w : F) (e : x^2 = M*w^2) : x = 0 ∧ w = 0 := by
    by_cases hw : w = 0
    · simpa [hw] using e
    exfalso
    exact ns ⟨x/w, by rw [← sq,div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]⟩
  have bad (hu : u = 0) (hv : v = 0) : False := by
    obtain ⟨hx,hy⟩ := zero y (by simpa [hu,sub_eq_zero] using h.1.symm)
    exact nz ⟨hu,hv,hx,hy,(zero z (by simpa [hu,hv,sub_eq_zero] using h.2.symm)).2⟩
  constructor <;> by_contra! hh
  · exact bad hh.1 hh.2
  · exact bad (by linear_combination 2 * hh.1 - hh.2) (by linear_combination hh.2-hh.1)

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
