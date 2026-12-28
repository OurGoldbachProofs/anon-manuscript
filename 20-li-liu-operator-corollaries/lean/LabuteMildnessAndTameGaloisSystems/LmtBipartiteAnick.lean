import LabuteMildnessAndTameGaloisSystems.LmtCrossInversions
import LabuteMildnessAndTameGaloisSystems.LmtAnick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B J : Type}

def commutingRules (K : Type) [Field K] (w : A ⊕ B → ℕ) (u : J → A) (v : J → B) :
    System (edges u v) w Unit K where
  rhs i _ := [.inr (v i),.inl (u i)]
  coeff _ _ := 1
  rank := inversions
  homogeneous i _ := by simp [weight,edges,add_comm]
  lower i _ := swap_smaller _ _

theorem weighted_bipartite [Fintype A] [Fintype B] [Fintype J] (K : Type) [Field K]
    (w : A ⊕ B → ℕ) (hw : ∀ i, 0 < w i) (u : J → A) (v : J → B)
    (h : Function.Injective fun i => (u i,v i)) :
    StronglyFree (commutingRules K w u v) :=
  anick_criterion _ (bipartite_words h) hw

end LabuteMildnessAndTameGaloisSystems

end
