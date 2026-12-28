import LabuteMildnessAndTameGaloisSystems.LmtWordAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A K : Type} [Field K] [LinearOrder A]

def Leading (w : A → ℕ) (f : WordAlgebra A K) (x : FreeMonoid A) : Prop :=
  x ∈ f.coeff.support ∧ ∀ y ∈ f.coeff.support, y ≠ x →
    DegreeLex w (· < ·) y.toList x.toList

theorem leader_exists (w : A → ℕ) {f : WordAlgebra A K} (h : f ≠ 0) :
    ∃ x, Leading w f x := by
  classical
  let key := fun x : FreeMonoid A => (toLex (weight w x.toList,x.toList))
  have hn : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun he => h (MonoidAlgebra.coeff_injective he))
  obtain ⟨x,hx,e⟩ := Finset.exists_max_image _ key hn
  refine ⟨x,hx,fun y hy ne => ?_⟩
  have k : key y < key x := (e y hy).lt_of_ne fun t => ne
    (congrArg (fun u => FreeMonoid.ofList (ofLex u).2) t)
  exact Prod.Lex.lt_iff.mp k

end LabuteMildnessAndTameGaloisSystems

end
