import AffineShiftedStrip.CartierDeletion.Truncated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion.CartierWindow
open Finset
noncomputable section

section Coordinates
variable {R : Type*} [CommRing R]

/-- Translation-free coordinates in the augmentation ideal still cube
to zero. The coefficient ring can contain the other five directions. -/
theorem cubes (x y : R) (hc : (3:R) = 0) (hx : x^3 = 0) (hy : y^3 = 0) :
    (x+y)^3 = 0 := by
  linear_combination hx + hy + (x^2*y+x*y^2)*hc

theorem shear (x y b : R) (hy : y^3 = 0) :
    (x+b*y)^2*y^2 = x^2*y^2 := by
  linear_combination (2*x*b+b^2*y)*hy

/-- Exact elementary substitution in R[u]/u³. The derivative contributes
one factor of a and the top power contributes two. The middle term of
the transformed density contributes zero to the top coefficient. -/
theorem change (u a b c d e : R) (hc : (3:R) = 0) (hu : u^3 = 0) :
    let v := a*u+b*u^2
    (a+2*b*u)*(c+d*v+e*v^2) = a*c+(2*b*c+a^2*d)*u+a^3*e*u^2 := by
  dsimp
  linear_combination (a*b*d*u^2)*hc +
    (2*b^2*d+4*a^2*b*e+5*a*b^2*e*u+2*b^3*e*u^2)*hu

/-- A change adding a constant nilpotent from other axes has no
effect on the leading coefficient in the selected axis. -/
theorem translate (u a c d e : R) :
    c+d*(u+a)+e*(u+a)^2 = (c+d*a+e*a^2)+(d+2*e*a)*u+e*u^2 := by ring

theorem compose (l : List R) (e : R) :
    l.foldr (fun a v => a^3*v) e = l.prod^3*e := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons,ih,List.prod_cons,mul_pow,mul_assoc]

end Coordinates

/-- One finite chart theorem, from the enlarged-family estimate through
all Smith layers. The local analytic inequalities are explicit inputs. -/
theorem chart {ι : Type*} (I : Finset ι) (w : ι → ℝ) (es : ι → List ℕ)
    (t M : ℕ) (ε C : ℝ) (l : ι → ℕ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∀ i ∈ I, (es i).length = 6)
    (hM : 0 < M) (large : 6 ≤ ε*M) (he : 0 ≤ ε) (small : ε ≤ 1) (hc : 0 ≤ C)
    (start : ∀ i ∈ I, 0 ≤ l i 0) (chain : ∀ i ∈ I, Monotone (l i))
    (cost : ∀ i ∈ I, ∀ j < M, ∃ J d e : ℝ, l i j = J+d ∧
      2*((es i).sum:ℝ)+J ≤ e+12*(l i (j+1)-l i j)+2*d ∧ e ≤ 3*J)
    (tail : ∀ a : ℝ, (∑ i ∈ I with a ≤ l i M, w i) ≤ C * (3:ℝ)^(-a)) :
    (∑ i ∈ I, w i * (3:ℝ)^((es i).map (min t)).sum) ≤
      ((6*t+1:ℕ):ℝ) * (C*(3:ℝ)^(ε*(6*t:ℕ))) := by
  apply mean_kernel _ _ _ _ _ _ hw he hc hs
  intro k
  have r := volume I w (fun i => ((es i).sum:ℝ)) ε C M l hw (by intros; positivity)
    hM large small start chain cost tail k
  simpa only [Nat.cast_le] using r

end
end AffineShiftedStrip.CartierDeletion.CartierWindow
