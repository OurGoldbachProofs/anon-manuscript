import TwistCompatibility.Elliptic.Boundary.Avoidance

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (pair samePair A)
open Boundary (F Pair)

abbrev Local := Pair × Pair

def hilbert (e : F) (x y : Local) : F :=
  pair x.1 y.2 + pair x.2 y.1 + e * pair x.1 y.1

structure Rule (e : F) where
  test : Local →ₗ[F] Pair
  iso : ∀ x y, test x = 0 → test y = 0 → hilbert e x y = 0

def units (e : F) : Rule e where
  test := LinearMap.fst _ _ _
  iso := by
    intro x y hx hy
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    simp [hilbert,pair,hx,hy]

def graph (s e z : F) : Rule e where
  test := LinearMap.snd _ _ _ - (A s e z).mulVecLin.comp (LinearMap.fst _ _ _)
  iso := by
    intro x y hx hy
    change x.2 - _ = 0 at hx
    change y.2 - _ = 0 at hy
    unfold hilbert
    rw [sub_eq_zero.mp hx,sub_eq_zero.mp hy]
    exact samePair _ _ _ _ _

/-- If neither failed choice has zero valuation, orthogonality forces equal
valuations but different localizations. Adding them restores the unit test. -/
def Exchange {e : F} (R : F → Rule e) : Prop :=
  ∀ x y, (R 0).test x = 0 → (R 1).test y = 0 → x.1 ≠ 0 → y.1 ≠ 0 →
    hilbert e x y = 0 → x.1 = y.1 ∧ x ≠ y

theorem parallel : ∀ x y : Pair, x ≠ 0 → y ≠ 0 → pair x y = 0 → x = y := by
  decide +kernel

variable {e : F}
def additive (B : Pair →ₗ[F] Pair)
    (h : ∀ v w, hilbert e (v,B v) (w,B w) = 0) (z : F) : Rule e where
  test := LinearMap.snd _ _ _ - (B + z • LinearMap.id).comp (LinearMap.fst _ _ _)
  iso := by
    intro x y hx hy
    have ax : x.2 = B x.1 + z • x.1 := sub_eq_zero.mp hx
    have ay : y.2 = B y.1 + z • y.1 := sub_eq_zero.mp hy
    have t := h x.1 y.1
    simp only [hilbert,pair,ax,ay,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at t ⊢
    grind

theorem additive_exchange (B : Pair →ₗ[F] Pair)
    (h : ∀ v w, hilbert e (v,B v) (w,B w) = 0) : Exchange (additive B h) := by
  intro x y hx hy nx ny orth
  have ax : x.2 = B x.1 + (0:F) • x.1 := sub_eq_zero.mp hx
  have ay : y.2 = B y.1 + (1:F) • y.1 := sub_eq_zero.mp hy
  simp only [zero_smul,add_zero,one_smul] at ax ay
  constructor
  · apply parallel _ _ nx ny
    have t := h x.1 y.1
    simp only [hilbert,pair,ax,ay,Pi.add_apply] at t orth ⊢
    grind
  · rintro rfl
    exact nx (add_left_cancel ((add_zero (B x.1)).trans (ax.symm.trans ay))).symm

/-- Coordinates are chosen with common unit line spanned by (1,0). -/
def collision (e t : F) : Rule e where
  test := {
    toFun := fun x => ![x.1 1, x.2 1 + t * x.1 0]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp
      ring
    map_smul' := by
      intro r x
      ext i
      fin_cases i <;> simp
      ring }
  iso := by
    intro x y hx hy
    have u := congrFun hx 0
    have v := congrFun hx 1
    have w := congrFun hy 0
    have r := congrFun hy 1
    simp [hilbert,pair] at u v w r ⊢
    grind

def multiplicative (e t : F) (even : Bool) (z : F) : Rule e :=
  if even && z == 0 then units e else collision e (t + z)

theorem multiplicative_exchange (e t : F) (even : Bool) :
    Exchange (multiplicative e t even) := by
  intro x y hx hy nx ny _
  cases even
  · simp only [multiplicative,Bool.false_and,Bool.false_eq_true,↓reduceIte,add_zero] at hx hy
    have u := congrFun hx 0
    have v := congrFun hx 1
    have w := congrFun hy 0
    have r := congrFun hy 1
    simp [collision] at u v w r
    constructor
    · apply parallel _ _ nx ny
      simp [pair,u,w]
    · rintro rfl
      apply nx
      ext j
      fin_cases j <;> simp <;> grind
  · exact (nx (by simpa [multiplicative,units] using hx)).elim

theorem additive_reject (B : Pair →ₗ[F] Pair)
    (h : ∀ v w, hilbert e (v,B v) (w,B w) = 0) (u : Pair) (hu : u ≠ 0) :
    (additive B h 0).test (0,u) ≠ 0 := by
  simp [additive,hu]

theorem multiplicative_reject (e t : F) (even : Bool) (u : Pair) (hu : u 1 ≠ 0) :
    (multiplicative e t even 1).test (0,u) ≠ 0 := by
  intro h
  apply hu
  simpa [multiplicative,collision] using congrFun h 1

end TwistCompatibility.Elliptic.Restoration
