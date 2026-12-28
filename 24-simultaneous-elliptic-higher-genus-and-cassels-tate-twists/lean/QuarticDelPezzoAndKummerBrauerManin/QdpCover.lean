module
public import QuarticDelPezzoAndKummerBrauerManin.QdpMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {K : Type} [Field K]

def weights (w x : Slot → K) (i : Slot) := w i * (x i)^2

def pointOn (r w x : Slot → K) := x ≠ 0 ∧ onSurface r (weights w x)

def onCover (P : Quintic K) (r w x : Slot → K) (t v : K) :=
  pointOn r w x ∧ polynomial P t ≠ 0 ∧ v^2 = coverValue P r (weights w x) t

theorem linear_section (P : Quintic K) (r w x : Slot → K) (h : pointOn r w x)
    (e : moment r (weights w x) 2 = 0)
    (ne : moment r (weights w x) 3 ≠ 0) (v : K) (t : K)
    (ht : t = (v^2 - (P.a*moment r (weights w x) 3 + moment r (weights w x) 4)) /
      moment r (weights w x) 3) (smooth : polynomial P t ≠ 0) :
    onCover P r w x t v := by
  refine ⟨h,smooth,?_⟩
  rw [linear_cover P h.2 e,ht]
  field_simp
  ring

theorem converse_section {P : Quintic K} {r w x : Slot → K} {t v : K}
    (h : onCover P r w x t v) (e : moment r (weights w x) 2 = 0)
    (ne : moment r (weights w x) 3 ≠ 0) :
    t = (v^2 - (P.a*moment r (weights w x) 3 + moment r (weights w x) 4)) /
      moment r (weights w x) 3 := by
  apply (eq_div_iff ne).mpr
  rw [h.2.2,linear_cover P h.1.2 e]
  ring

theorem cover_fiber {P : Quintic K} {r w x : Slot → K} {t u v : K}
    (h : onCover P r w x t v) (k : onCover P r w x t u) : u = v ∨ u = -v :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (k.2.2.trans h.2.2.symm)

end Qdp
