import TwistCompatibility.Genus2.PadicGeneral.Orthogonal

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {n t x y : ℚ_[p]} {a b : SC}

/-- An unspecified component may be used at zero. -/
def mark (x : ℚ_[p]) (a : SC) : Prop := x ≠ 0 → a = cl x

theorem marked_class (x : ℚ_[p]) : mark x (cl x) := fun _ => rfl

theorem mark_mul (h : mark x a) (k : mark y b) : mark (x*y) (a+b) := by
  intro he
  have hx := left_ne_zero_of_mul he
  have hy := right_ne_zero_of_mul he
  rw [h hx,k hy,cl_mul hx hy]

/-- Homogeneous Steinberg relation, allowing even a vanishing sum. -/
theorem mark_add (hp : p ≠ 2) {z : ℚ_[p]} {c : SC}
    (hx : x ≠ 0) (ha : mark x a) (hb : mark y b) (hc : mark z c) (he : x+y = z) :
    symbol (bit (-1 : ZMod p)) (a+c) (b+c) = 0 := by
  have hw : z-y = x := by rw [← he,add_sub_cancel_right]
  have hz : z ≠ y := sub_ne_zero.mp (by rwa [hw])
  have ht := symbol_gap hp hz hc hb
  rw [← neg_sub z y,hw,cl_neg hx,mn,← ha hx] at ht
  have hh : ∀ (e : 𝔽) (u v w : SC),
      symbol e w v = symbol e w ((0,e)+u) + symbol e v u →
      symbol e (u+w) (v+w) = 0 := by decide +kernel
  exact hh _ _ _ _ ht

/-- The three Steinberg relations used in multiplication. -/
theorem cancel_symbols (e : 𝔽) (a b c d A B N U V : SC)
    (h₀ : symbol e (b+d+N+(a+c)) (A+(a+c)) = 0)
    (h₁ : symbol e (d+U+(a+B)) (b+A+(a+B)) = 0)
    (h₂ : symbol e (b+V+(c+B)) (d+A+(c+B)) = 0) :
    symbol e N A + symbol e (U+V) (A+B) =
      (symbol e N a + symbol e U (a+b)) + (symbol e N c + symbol e V (c+d)) := by
  simp only [symbol,Prod.fst_add,Prod.snd_add] at *
  grind

/-- For a generator T with T²=tT−n, this character pairs T with
the unit a+bT, up to the character of minus one on its norm. -/
def eta (w : QuadraticAlgebra ℚ_[p] (-n) t) : 𝔽 :=
  let e := bit (-1 : ZMod p)
  symbol e (cl n) (cl w.re) + symbol e (cl w.norm) (cl w.re + cl w.im)

variable {w z : QuadraticAlgebra ℚ_[p] (-n) t}

theorem eta_mark (hn : n ≠ 0) (hw : w.norm ≠ 0) (ha : mark w.re a) (hb : mark w.im b) :
    eta w = symbol (bit (-1 : ZMod p)) (cl n) a +
      symbol (bit (-1 : ZMod p)) (cl w.norm) (a+b) := by
  by_cases hi : w.im = 0
  · have h : w.norm = w.re^2 := by simp [QuadraticAlgebra.norm_def,hi,pow_two]
    have hu : w.re ≠ 0 := fun h' => hw (by rw [h,h']; simp)
    have hc := cl_square hw (by rw [h]; exact IsSquare.sq _)
    simp [eta,hc,ha hu,symbol]
  by_cases hr : w.re = 0
  · have h : w.norm = n * w.im^2 := by simp [QuadraticAlgebra.norm_def,hr]; ring
    have hc : cl w.norm = cl n := by
      rw [h,cl_mul hn (pow_ne_zero _ hi),cl_square (pow_ne_zero _ hi) (IsSquare.sq _),add_zero]
    simp only [eta,hc,hb hi,symbol,Prod.fst_add,Prod.snd_add]
    grind
  rw [ha hr,hb hi]
  rfl

theorem eta_base (n t : ℚ_[p]) (hx : x ≠ 0) :
    eta (algebraMap ℚ_[p] (QuadraticAlgebra ℚ_[p] (-n) t) x) =
      symbol (bit (-1 : ZMod p)) (cl n) (cl x) := by
  simp only [eta,QuadraticAlgebra.norm_algebraMap,cl_square (pow_ne_zero _ hx) (IsSquare.sq _)]
  change symbol _ (cl n) (cl x) + symbol _ 0 _ = _
  simp [symbol]

theorem eta_scalar (hn : n ≠ 0) (hx : x ≠ 0) (hw : w.norm ≠ 0) :
    eta (x • w) = symbol (bit (-1 : ZMod p)) (cl n) (cl x) + eta w := by
  have h : (x • w).norm = x^2 * w.norm := QuadraticAlgebra.norm_smul x w
  have he := eta_mark hn (w := x • w) (by rw [h]; exact mul_ne_zero (pow_ne_zero _ hx) hw)
    (a := cl x + cl w.re) (b := cl x + cl w.im)
    (by rw [QuadraticAlgebra.re_smul]; exact mark_mul (marked_class _) (marked_class _))
    (by rw [QuadraticAlgebra.im_smul]; exact mark_mul (marked_class _) (marked_class _))
  rw [he,h,cl_mul (pow_ne_zero _ hx) hw,cl_square (pow_ne_zero _ hx) (IsSquare.sq _),
    zero_add,add_add_add_comm (cl x),twice,zero_add]
  simp only [eta,symbol,Prod.fst_add,Prod.snd_add]
  grind

theorem eta_mul_scalar (hn : n ≠ 0) (hw : w.norm ≠ 0) (hz : z.norm ≠ 0) (hi : w.im = 0) :
    eta (w*z) = eta w + eta z := by
  have he : w = algebraMap ℚ_[p] (QuadraticAlgebra ℚ_[p] (-n) t) w.re :=
    QuadraticAlgebra.ext rfl hi
  have ha : w.re ≠ 0 := by
    intro h
    apply hw
    simp [QuadraticAlgebra.norm_def,hi,h]
  conv => lhs; arg 1; lhs; rw [he]
  conv => rhs; lhs; rw [he]
  rw [eta_base n t ha,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,eta_scalar hn ha hz]

theorem eta_mul (hp : p ≠ 2) (hn : n ≠ 0) (hw : w.norm ≠ 0) (hz : z.norm ≠ 0) :
    eta (w*z) = eta w + eta z := by
  by_cases hb : w.im = 0
  · exact eta_mul_scalar hn hw hz hb
  by_cases hd : z.im = 0
  · rw [mul_comm,add_comm]
    exact eta_mul_scalar hn hz hw hd
  have h := mark_add hp (mul_ne_zero (mul_ne_zero hb hd) hn)
    (mark_mul (mark_mul (marked_class _) (marked_class _)) (marked_class _))
    (marked_class (w*z).re) (mark_mul (marked_class w.re) (marked_class z.re)) (by
      rw [QuadraticAlgebra.re_mul]
      ring)
  have k := mark_add hp (mul_ne_zero hd hw)
    (mark_mul (marked_class _) (marked_class _))
    (mark_mul (marked_class w.im) (marked_class (w*z).re))
    (mark_mul (marked_class w.re) (marked_class (w*z).im)) (by
      rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.norm_def]
      ring)
  have l := mark_add hp (mul_ne_zero hb hz)
    (mark_mul (marked_class _) (marked_class _))
    (mark_mul (marked_class z.im) (marked_class (w*z).re))
    (mark_mul (marked_class z.re) (marked_class (w*z).im)) (by
      rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.norm_def]
      ring)
  simp only [eta,map_mul,cl_mul hw hz]
  exact cancel_symbols _ _ _ _ _ _ _ _ _ _ h k l

theorem eta_product {ι : Type} (hp : p ≠ 2) (hn : n ≠ 0) (s : Finset ι)
    (f : ι → QuadraticAlgebra ℚ_[p] (-n) t) (h : ∀ i ∈ s, (f i).norm ≠ 0) :
    eta (∏ i ∈ s, f i) = ∑ i ∈ s, eta (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have he := eta_base n t (show (1 : ℚ_[p]) ≠ 0 from one_ne_zero)
    rw [map_one,cl_square one_ne_zero IsSquare.one] at he
    simp [he,symbol]
  | @insert i s hi ih =>
    have ht (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have he : (∏ j ∈ s, f j).norm ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr ht
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      eta_mul hp hn (h i (Finset.mem_insert_self _ _)) he,ih ht]

end TwistCompatibility.Genus2.PadicGeneral.Mumford
