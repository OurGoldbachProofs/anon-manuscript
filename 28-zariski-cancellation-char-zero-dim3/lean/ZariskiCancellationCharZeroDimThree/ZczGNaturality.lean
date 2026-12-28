import ZariskiCancellationCharZeroDimThree.ZczGMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem gupta_natural (m : ℕ) (f : R →ₐ[k] S) (r : Fin 4 → R) :
    guptaForward m (fun i => f (r i)) =
      ((fun i => f ((guptaForward m r).1 i)), f (guptaForward m r).2) := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [guptaForward, guptaC, guptaDelta, guptaP]
  · simp [guptaForward, guptaC, guptaDelta, guptaP, guptaQ]

theorem gupta_back_natural (m : ℕ) (f : R →ₐ[k] S) (v : Fin 4 → R) (w : R) :
    guptaBack m (fun i => f (v i)) (f w) = (fun i => f (guptaBack m v w i)) := by
  funext i
  fin_cases i <;>
    simp [guptaBack, guptaH, guptaD, guptaDelta, guptaQ]

end ZariskiCancellationCharZeroDimThree
