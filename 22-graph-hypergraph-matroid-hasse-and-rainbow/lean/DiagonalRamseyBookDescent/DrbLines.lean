import Mathlib
import DiagonalRamseyBookDescent.DrbReuse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem widenPage {x y z D : ℝ} (h : pageLine x y D)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < D) (hz : x ≤ z) : pageLine z y D := by
  intro g hg S k l bad
  exact (h g hg S k l bad).trans (by gcongr)


/-- Arithmetic rules for lines bounding the number of pages. -/
inductive LineProof : ℝ → ℝ → ℝ → Prop
  | seed {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : x+y ≤ x*y) : LineProof x y 1
  | flip {x y D : ℝ} (old : LineProof x y D) : LineProof y x D
  | relax {x y D z : ℝ} (old : LineProof x y D) (hx : 0 < x) (hy : 0 < y)
      (hd : 0 < D) (hz : x ≤ z) : LineProof z y D
  | lift {n : ℕ} {p δ L M a h s c d x y b D U V E : ℝ} (old : LineProof x y D)
      (hD : 0 < D) (hc : ticket n n 0 p L M a h s c d)
      (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
      (hr : 100000+x ≤ L*100000*x) (hw : 1 ≤ M*b)
      (hd : 0 < δ) (hU : 1 ≤ U) (hV : 1 ≤ V)
      (hu : x ≤ U^2) (hv : y*b ≤ V^2) (hE : 0 < E)
      (hsz : V ≤ ((1-p-δ)*V-1)*E) (hco : 100000*D ≤ δ^(n+1)*E^2) : LineProof U V E

theorem lineSound {x y D : ℝ} (pr : LineProof x y D) : pageLine x y D := by
  induction pr with
  | seed hx hy hs => exact pageClassical hx hy hs
  | flip _ ih => exact flipLine ih
  | relax _ hx hy hd hz ih => exact widenPage ih hx hy hd hz
  | lift _ hD hc hx hy hb hr hw hd hU hV hu hv hE hsz hco ih =>
    exact upgradeLine ih hD hc hx hy hb hr hw hd hU hV hu hv hE hsz hco

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.widenPage
#print axioms DiagonalRamseyBookDescent.lineSound
