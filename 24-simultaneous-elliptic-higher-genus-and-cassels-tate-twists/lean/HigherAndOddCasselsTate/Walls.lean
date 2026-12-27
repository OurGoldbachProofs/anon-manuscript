import HigherAndOddCasselsTate.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Walls
open Finset LinearMap Module
variable {ι : Type} [Fintype ι]

lemma product (S : Signs ι) (s : Finset ι) :
    ∏ i ∈ s, S.localSign i = (-1:ℤ)^(s.filter fun i => S.localSign i = -1).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [prod_insert h,filter_insert,ih]
    rcases S.unitSign i with e|e
    · simp [e]
    simp [e,show i ∉ s.filter (fun i => S.localSign i = -1) from
      fun f => h (mem_filter.mp f).1,pow_succ']

theorem incompatible (S : Signs ι) (e : S.rank = 0) :
    (∏ i, S.localSign i) ≠ -1 := by rw [← S.parity,e,pow_zero]; decide

theorem forced_minus (S : Signs ι) (m t d : ℕ) (size : m + S.rank + 2*d = m + 1 + 2*t) :
    (∏ i, S.localSign i) = -1 := by
  have e : S.rank = 2*(t-d)+1 := by omega
  rw [← S.parity,e,pow_succ,pow_mul]
  norm_num

omit [Fintype ι] in
theorem sign_of_update [DecidableEq ι] (w : ι → ℤ) (s : Finset ι) (a : ι) (ha : a ∉ s)
    (old : ∏ i ∈ s, w i = 1) (neg : w a = -1) :
    ∏ i ∈ insert a s, w i = -1 := by
  classical
  rw [prod_insert ha,old,neg,mul_one]

theorem kummer_cycle :
    let down := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    (∀ x : ZMod 4, (2:ℕ) • x = 0 → down x = 0) ∧
    down 1 = 1 ∧ (2:ℕ) • (1 : ZMod 4) ≠ 0 ∧ down ((2:ℕ) • 1) = 0 ∧
    (∀ x : ZMod 2, ((2:ℕ) • x.val : ℕ) % 2 = 0) := by
  decide

theorem lift_criterion {G : Type} [AddCommGroup G] (x : G) :
    (∃ a y : G, (2:ℕ) • a = 0 ∧ x = a + (2:ℕ) • y) ↔
      ∃ y : G, (2:ℕ) • x = (4:ℕ) • y := by
  constructor
  · rintro ⟨a,y,h,rfl⟩
    exact ⟨y,by rw [smul_add,h,zero_add,← mul_smul,show (2:ℕ)*2 = 4 from rfl]⟩
  rintro ⟨y,e⟩
  refine ⟨x-(2:ℕ) • y,y,?_,by abel⟩
  rw [smul_sub,e,← mul_smul,show (2:ℕ)*2 = 4 from rfl,sub_self]

/-- Skew symmetry gives alternation at the second binary layer even
when it fails at the first one. -/
theorem upper_diag {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (b : G →+ G →+ D) (sk : ∀ x y, b x y = -b y x) (x : G) :
    b x ((2:ℕ) • x) = 0 := by
  rw [map_nsmul,two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp (sk x x)

theorem lift_independent {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (b : G →+ G →+ D) (x y z : G) (h : (2:ℕ) • x = (2:ℕ) • y) :
    b x ((2:ℕ) • z) = b y ((2:ℕ) • z) := by
  have e := congrArg (fun u => b u z) h
  simpa only [map_nsmul,AddMonoidHom.smul_apply] using e

theorem nonalternating :
    (∀ x y : ZMod 2, x*y = -(y*x)) ∧
    (∀ x : ZMod 2, (∀ y, x*y = 0) → x = 0) ∧ (1:ZMod 2)*1 ≠ 0 := by decide

theorem isogeny_plane :
    let b := fun x y : ZMod 3 × ZMod 3 => x.1*y.2 - x.2*y.1
    (∀ x y, b x y = -b y x) ∧ (∀ x, b x x = 0) ∧
    (∀ x, (∀ y, b x y = 0) → x = (0,0)) ∧ b (1,0) (0,1) = 1 ∧
    (∀ x : ZMod 3 × ZMod 3, (3:ℕ) • x = 0) ∧
    ¬ ∃ f : (ZMod 3 × ZMod 3) → Unit, Function.Injective f := by
  dsimp
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨f,h⟩
  have e := h (show f (0,0) = f (1,0) from Subsingleton.elim _ _)
  exact zero_ne_one (congrArg Prod.fst e)

theorem linear_term (z : ZMod 3) :
    (Matrix.det !![0,1+z; 2-z,0] : ZMod 3) = z^2-z-2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

theorem schur_wall (d : ZMod 2) :
    (Matrix.det !![1,0,1,0; 0,1,0,1; 1,0,0,d; 0,1,d,0] : ZMod 2) ≠
      (Matrix.det !![0,d; d,0] : ZMod 2) := by
  revert d
  decide

end Walls

end HigherAndOddCasselsTate
