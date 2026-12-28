module
public import QuarticDelPezzoAndKummerBrauerManin.QdpQuintic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {K : Type} [CommRing K]

def moment (r u : Slot → K) (n : ℕ) := ∑ i, u i * r i ^ n

def coverValue (P : Quintic K) (r u : Slot → K) (t : K) :=
  ∑ i, u i * divided P t (r i)

theorem cover_moments (P : Quintic K) (r u : Slot → K) (t : K) :
    coverValue P r u t =
      (t^4 + P.a*t^3 + P.b*t^2 + P.c*t + P.d)*moment r u 0 +
      (t^3 + P.a*t^2 + P.b*t + P.c)*moment r u 1 +
      (t^2 + P.a*t + P.b)*moment r u 2 + (t+P.a)*moment r u 3 + moment r u 4 := by
  simp only [moment, Finset.mul_sum, ← Finset.sum_add_distrib,coverValue]
  apply Finset.sum_congr rfl
  intro i _
  unfold divided
  ring

def onSurface (r u : Slot → K) := moment r u 0 = 0 ∧ moment r u 1 = 0

theorem cover_quadratic (P : Quintic K) {r u : Slot → K} (h : onSurface r u) (t : K) :
    coverValue P r u t = moment r u 2 * t^2 + (P.a * moment r u 2 + moment r u 3)*t +
      (P.b * moment r u 2 + P.a * moment r u 3 + moment r u 4) := by
  rw [cover_moments,h.1,h.2]
  ring

theorem linear_cover (P : Quintic K) {r u : Slot → K} (h : onSurface r u)
    (e : moment r u 2 = 0) (t : K) :
    coverValue P r u t = moment r u 3*t + (P.a*moment r u 3 + moment r u 4) := by
  rw [cover_quadratic P h,e]
  ring

end Qdp
