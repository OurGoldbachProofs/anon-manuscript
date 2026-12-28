import LabuteMildnessAndTameGaloisSystems.LmtRankFunction
import LabuteMildnessAndTameGaloisSystems.LmtAnick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [LinearOrder A] [Finite A]
variable {W : J → List A} {w : A → ℕ}

def lexSystem (hw : ∀ i, 0 < w i) (rhs : J → D → List A) (coeff : J → D → K)
    (hg : ∀ i d, weight w (rhs i d) = weight w (W i))
    (hl : ∀ i d, rhs i d < W i) : System W w D K where
  rhs := rhs
  coeff := coeff
  rank s := (earlier w s).ncard
  homogeneous := hg
  lower i d a b := by
    have e : weight w (a ++ rhs i d ++ b) = weight w (a ++ W i ++ b) := by
      simp only [weight_append,hg]
    apply earlier_strict hw e
    exact (homogeneous_order w _ e).mp (weighted_lex_stable hw
      (Or.inr ⟨hg i d,hl i d⟩) a b)

end LabuteMildnessAndTameGaloisSystems

end
