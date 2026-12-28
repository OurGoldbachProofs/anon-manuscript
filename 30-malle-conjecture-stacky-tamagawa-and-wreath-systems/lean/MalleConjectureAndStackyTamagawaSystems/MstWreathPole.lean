import MalleConjectureAndStackyTamagawaSystems.MstInfiniteFibers
import MalleConjectureAndStackyTamagawaSystems.MstPoleProduct
import MalleConjectureAndStackyTamagawaSystems.MstPoleSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- Only the fibers of largest order contribute to the scaled limit. -/
theorem wreathPole {I : Type*} (F : I → ℝ → ℝ) (a : ℝ) (b : ℕ)
    (order : I → ℕ) (c bound : I → ℝ)
    (ho : ∀ i, order i ≤ b) (hs : Summable bound)
    (hc : ∀ i, poleLimit (F i) a (order i) (c i))
    (hd : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, ‖h^b * F i (a+h)‖ ≤ bound i) :
    poleLimit (fun x => ∑' i, F i x) a b (∑' i, if order i = b then c i else 0) :=
  dominatedFibers F _ bound hs (fun i => commonScale (hc i) (ho i)) hd

theorem lowerBackground {F G H : ℝ → ℝ} {a c d e : ℝ} {m n b : ℕ}
    (hf : poleLimit F a m c) (hg : poleLimit G a n d) (hh : poleLimit H a b e)
    (h : b < m+n) : poleLimit (fun s => H s + F s * G s) a (m+n) (c*d) :=
  higherPoleDominates hh (poleLimitMul hf hg) h

end MalleConjectureAndStackyTamagawaSystems
