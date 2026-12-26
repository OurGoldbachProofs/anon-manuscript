import TwistCompatibility.Genus2.PadicGeneral.DivSplit

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

variable {a b t l : ℚ_[p][X]} {c : ℚ_[p]}

theorem scalar_divides (h : v^2 - polynomial r d = C c * u) :
    u ∣ v^2 - polynomial r d := h.symm ▸ dvd_mul_left u (C c)

/-- For the divisor cut out by y = v(X), regularization preserves squareness. -/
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

theorem principal (hr : Function.Injective r) (hd : d ≠ 0) (hc : c ≠ 0) (hu : u.Monic)
    (h : v^2 - polynomial r d = C c * u) : descent r d u = 0 := by
  have hdiv := scalar_divides h
  have ht (i : Fin 5) : descent r d u i = cl ((-d) ^ u.natDegree) + cl c := by
    have hn := regular_ne hr hd hdiv i
    have hs := cl_square (mul_ne_zero hc hn) (principal_square h i)
    rw [cl_mul hc hn,CharTwo.add_eq_zero] at hs
    rw [descent,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd)) hn,← hs]
  have hz := zero_sum hr hd hu hdiv
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,ht,twice] at hz
  exact funext fun i => (ht i).trans hz

theorem residual (hr : Function.Injective r) (hd : d ≠ 0) (hc : c ≠ 0)
    (hu : u.Monic) (hw : w.Monic)
    (h : v^2 - polynomial r d = C c * (u*w)) : descent r d u = descent r d w := by
  have he := principal hr hd hc (hu.mul hw) h
  rw [descent_mul hr hd hu hw (scalar_divides h)] at he
  exact CharTwo.add_eq_zero.mp he

/-- A Cantor addition certificate. Cancel t against its conjugate, then
replace the remaining product by the residual intersection with y = l(X). -/
theorem cantor (hr : Function.Injective r) (hd : d ≠ 0) (hc : c ≠ 0)
    (ht : t.Monic) (ha : a.Monic) (hb : b.Monic) (hw : w.Monic)
    (h₁ : t*a ∣ u^2 - polynomial r d) (h₂ : t*b ∣ v^2 - polynomial r d)
    (h : l^2 - polynomial r d = C c * (a*b*w)) :
    descent r d (t*a) + descent r d (t*b) = descent r d w := by
  have he := residual hr hd hc (ha.mul hb) hw h
  rw [descent_mul hr hd ha hb ((dvd_mul_right _ _).trans (scalar_divides h))] at he
  rw [descent_mul hr hd ht ha h₁,descent_mul hr hd ht hb h₂,add_add_add_comm,
    CharTwo.add_self_eq_zero,zero_add,he]

theorem inverse (h : Reduced r d u v) : Reduced r d u (-v) := by
  simpa [Reduced] using h

theorem twice_zero (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (u : ℚ_[p][X]) :
    descent r d u + descent r d u = 0 := CharTwo.add_self_eq_zero _

theorem two_divide {x' : ℚ_[p]} (ha : eval x u = 0) (hb : eval x' u = 0)
    (ht : x = x' → eval x (derivative u) = 0) : (X-C x)*(X-C x') ∣ u := by
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot u x from ha)
  apply mul_dvd_mul_left
  rw [dvd_iff_isRoot,IsRoot.def]
  by_cases he : x = x'
  · subst x'
    simpa [derivative_mul] using ht rfl
  rw [eval_mul,eval_sub,eval_X,eval_C] at hb
  exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (Ne.symm he))

/-- A secant through two points, or a tangent if their abscissas coincide. -/
theorem chord (hr : Function.Injective r) (hd : d ≠ 0)
    {x' y' m : ℚ_[p]} (hy : y^2 = rhs r d x) (hy' : y'^2 = rhs r d x')
    (hs : m * (x'-x) = y'-y)
    (ht : x = x' → 2*y*m = eval x (derivative (polynomial r d))) :
    Reduced r d ((X-C x)*(X-C x')) (C m * (X-C x) + C y) ∧
      descent r d ((X-C x)*(X-C x')) = kummer r d x + kummer r d x' := by
  have hdiv : (X-C x)*(X-C x') ∣ (C m * (X-C x) + C y)^2 - polynomial r d := by
    apply two_divide
    · simp [eval_point,hy]
    · simp [eval_point,hs,hy']
    intro he
    simp [pow_two,derivative_mul,← ht he]
    ring
  refine ⟨⟨(monic_X_sub_C x).mul (monic_X_sub_C x'),?_,?_,hdiv⟩,?_⟩
  · rw [(monic_X_sub_C x).natDegree_mul (monic_X_sub_C x'),natDegree_X_sub_C,
      natDegree_X_sub_C]
  · rw [degree_mul,degree_X_sub_C,degree_X_sub_C]
    apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_mul,degree_X_sub_C,max_lt_iff]
    exact ⟨lt_of_le_of_lt (add_le_add_left degree_C_le _) (by decide),
      lt_of_le_of_lt degree_C_le (by decide)⟩
  rw [descent_mul hr hd (monic_X_sub_C _) (monic_X_sub_C _) hdiv,linear hr hd,linear hr hd]

end TwistCompatibility.Genus2.PadicGeneral.Mumford
