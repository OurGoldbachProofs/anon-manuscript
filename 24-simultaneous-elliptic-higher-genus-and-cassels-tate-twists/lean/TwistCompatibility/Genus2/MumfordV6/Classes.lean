import TwistCompatibility.Genus2.PadicGeneral.DivReduce

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6

open Polynomial PadicGeneral.Mumford
open scoped Classical

/-- An additive coordinate system on multiplicative square classes. -/
structure Character (K A : Type*) [Field K] [AddCommGroup A] where
  cl : K → A
  cl_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → cl (x*y) = cl x + cl y
  twice : ∀ z : A, z + z = 0

variable {K A : Type*} [Field K] [AddCommGroup A]

/-- The full quotient, with its group operation written additively. -/
abbrev SquareClasses (K : Type*) [Field K] :=
  Additive (Kˣ ⧸ (powMonoidHom (α := Kˣ) 2).range)

def squareClass (x : K) : SquareClasses K :=
  if h : x = 0 then 0 else Additive.ofMul
    (QuotientGroup.mk' (powMonoidHom (α := Kˣ) 2).range (Units.mk0 x h))

theorem class_zero {x : K} (hx : x ≠ 0) : squareClass x = 0 ↔ IsSquare x := by
  rw [squareClass,dite_eq_right hx,QuotientGroup.mk'_apply,← ofMul_one,Equiv.apply_eq_iff_eq,
    QuotientGroup.eq_one_iff,MonoidHom.mem_range]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b.val,?_⟩
    have he : b^2 = Units.mk0 x hx := hb
    simpa [pow_two] using congrArg Units.val he.symm
  rintro ⟨b,rfl⟩
  refine ⟨Units.mk0 b (left_ne_zero_of_mul hx),?_⟩
  change (Units.mk0 b _) ^ 2 = Units.mk0 (b*b) _
  ext
  simp [pow_two]

def universal (K : Type*) [Field K] : Character K (SquareClasses K) where
  cl := squareClass
  cl_mul := by
    intro x y hx hy
    rw [squareClass,dite_eq_right (mul_ne_zero hx hy),squareClass,dite_eq_right hx,
      squareClass,dite_eq_right hy,Units.mk0_mul,map_mul,ofMul_mul]
  twice := by
    intro z
    obtain ⟨w,rfl⟩ := Additive.ofMul.surjective z
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ w
    rw [← ofMul_mul,← map_mul,QuotientGroup.mk'_apply,← ofMul_one,Equiv.apply_eq_iff_eq,
      QuotientGroup.eq_one_iff]
    exact ⟨u,pow_two u⟩

namespace Character

variable (B : Character K A)
variable {r : Fin 5 → K} {d c : K} {u v w : K[X]}

include B in
theorem eq_iff (a b : A) : a+b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (B.twice b).symm)
  rintro rfl
  exact B.twice a

theorem cl_square {x : K} (hx : x ≠ 0) (hs : IsSquare x) : B.cl x = 0 := by
  obtain ⟨y,rfl⟩ := hs
  rw [B.cl_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx),B.twice]

def regular (r : Fin 5 → K) (d : K) (u : K[X]) (i : Fin 5) : K :=
  if eval (r i) u = 0 then (-d * gap r i) * eval (r i) (derivative u) else eval (r i) u

def descent (r : Fin 5 → K) (d : K) (u : K[X]) (i : Fin 5) : A :=
  B.cl ((-d) ^ u.natDegree * regular r d u i)

theorem regular_ne (hr : Function.Injective r) (hd : d ≠ 0)
    (h : u ∣ v ^ 2 - polynomial r d) (i : Fin 5) : regular r d u i ≠ 0 := by
  unfold regular
  split
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) (gap_ne hr i))
      (simple_branch hr hd h i ‹_›)
  assumption

theorem regular_mul (hr : Function.Injective r) (hd : d ≠ 0)
    (h : u * w ∣ v ^ 2 - polynomial r d) (i : Fin 5) :
    regular r d (u*w) i = regular r d u i * regular r d w i := by
  by_cases hu : eval (r i) u = 0
  · have hw : eval (r i) w ≠ 0 := by
      intro he
      have hne := simple_branch hr hd h i (by rw [eval_mul,hu,zero_mul])
      apply hne
      rw [derivative_mul,eval_add,eval_mul,eval_mul,he,hu,mul_zero,zero_mul,zero_add]
    simp [regular,eval_mul,hu,hw,derivative_mul,mul_assoc]
  by_cases hw : eval (r i) w = 0
  · simp [regular,eval_mul,hu,hw,derivative_mul]
    ring
  simp [regular,eval_mul,hu,hw]

theorem descent_mul (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : u.Monic) (hw : w.Monic) (h : u * w ∣ v ^ 2 - polynomial r d) :
    B.descent r d (u*w) = B.descent r d u + B.descent r d w := by
  funext i
  have hn := neg_ne_zero.mpr hd
  have ha := regular_ne hr hd ((dvd_mul_right _ _).trans h) i
  have hb := regular_ne hr hd ((dvd_mul_left _ _).trans h) i
  rw [Pi.add_apply,descent,regular_mul hr hd h,hu.natDegree_mul hw,pow_add,mul_mul_mul_comm]
  exact B.cl_mul (mul_ne_zero (pow_ne_zero _ hn) ha) (mul_ne_zero (pow_ne_zero _ hn) hb)

/-- At the roots shared with the graph, differentiation restores the missing class. -/
theorem principal_square (h : v^2 - polynomial r d = C c * u) (i : Fin 5) :
    IsSquare (c * regular r d u i) := by
  have he := congrArg (eval (r i)) h
  rw [eval_sub,eval_pow,(at_branch r d i).1,sub_zero,eval_mul,eval_C] at he
  unfold regular
  split
  · rename_i hi
    rw [hi,mul_zero,sq_eq_zero_iff] at he
    have ht := congrArg (fun f => eval (r i) (derivative f)) h
    simp only [pow_two,derivative_sub,derivative_mul,derivative_C,eval_add,eval_mul,
      eval_sub,eval_C,(at_branch r d i).2,he,zero_mul,mul_zero,zero_add,zero_sub] at ht
    refine ⟨-d * gap r i,?_⟩
    rw [mul_left_comm c,← ht,neg_mul]
  rw [← he]
  exact IsSquare.sq _

/-- The coefficient of the principal equation is a square or exactly minus
the leading coefficient of the quintic, according to the degree parity. -/
theorem principal_coefficient (hd : d ≠ 0) (hc : c ≠ 0) (hu : u.Monic)
    (h : v^2 - polynomial r d = C c * u) : B.cl ((-d)^u.natDegree) = B.cl c := by
  have hn : (v^2).natDegree ≠ (polynomial r d).natDegree := by
    rw [natDegree_pow,quintic_degree _ hd]
    omega
  have he := congrArg leadingCoeff h
  have hg := congrArg natDegree h
  rw [leadingCoeff_mul,leadingCoeff_C,hu.leadingCoeff,mul_one] at he
  rw [natDegree_C_mul hc] at hg
  rcases hn.lt_or_gt with hl|hl
  · rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hl),polynomial,leadingCoeff_mul,
      leadingCoeff_C,(monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff,
      mul_one] at he
    rw [natDegree_sub_eq_right_of_natDegree_lt hl,quintic_degree _ hd] at hg
    rw [← hg,← he,show (5:ℕ) = 2*2+1 by decide,pow_succ,pow_mul]
    have h0 := neg_ne_zero.mpr hd
    rw [B.cl_mul (pow_ne_zero _ (pow_ne_zero _ h0)) h0,
      B.cl_square (pow_ne_zero _ (pow_ne_zero _ h0)) (IsSquare.sq _),zero_add]
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hl),leadingCoeff_pow] at he
  rw [natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_pow] at hg
  rw [← hg,← he,mul_comm 2,pow_mul,
    B.cl_square (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr hd))) (IsSquare.sq _),
    B.cl_square (he.symm ▸ hc) (IsSquare.sq _)]

theorem residual (hr : Function.Injective r) (hd : d ≠ 0) (hc : c ≠ 0)
    (hu : u.Monic) (hw : w.Monic)
    (h : v^2 - polynomial r d = C c * (u*w)) : B.descent r d u = B.descent r d w := by
  have hdiv : u*w ∣ v^2 - polynomial r d := by rw [h]; exact dvd_mul_left _ _
  have hz : B.descent r d (u*w) = 0 := by
    funext i
    rw [descent,B.cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd)) (regular_ne hr hd hdiv i),
      B.principal_coefficient hd hc (hu.mul hw) h,← B.cl_mul hc (regular_ne hr hd hdiv i)]
    exact B.cl_square (mul_ne_zero hc (regular_ne hr hd hdiv i)) (principal_square h i)
  rw [B.descent_mul hr hd hu hw hdiv] at hz
  exact funext fun i => (B.eq_iff _ _).mp (congrFun hz i)

end Character
end TwistCompatibility.Genus2.MumfordV6
