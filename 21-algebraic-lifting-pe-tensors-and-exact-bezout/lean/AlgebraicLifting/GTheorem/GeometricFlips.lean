import AlgebraicLifting.GTheorem.WallPath

/-! Reduction to a family of geometric flip paths and restriction identities, with the rank statements obtained by induction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}
variable {I J H R : Finset (Idx d)} {a : Word d (Index s)}
variable {p : ChamberPolar B.D}

def GeometricFlips (p : ChamberPolar B.D) : Prop :=
  ∃ D : Faces, ClosedUnderFacets D ∧
  ∀ m ≤ d,
  ∀ {I J H R : Finset (Idx d)} {a : Word d (Index s)}, Frame I J H R →
    2 * I.card + H.card = m → FreeFace B J a →
    ∀ b, Set.BijOn b (R : Set (Idx d)) (I : Set (Idx d)) →
    ∃ (n l : ℕ) (P : Form n) (Q : SquareForm l)
      (v : Tuple d (Index s) → E n) (L : E l →ₗ[ℝ] E n),
      P.IsSymm ∧
      (∀ U W, P (v (U ∘ b)) (v W) =
        (-1:ℝ)^I.card * p.T (I.piecewise U (remaining B J H a W))) ∧
      LinearMap.range L = Submodule.span ℝ (v '' {W | ∃ j ∈ R, W j = B.h}) ∧
      (∀ y, Q y = P (L y) (L y)) ∧
      Relation.ReflTransGen (Transition D m I.card) 0 (diagonal P,Q)

theorem GeometricFlips.flip (h : GeometricFlips p) : FlipLemma p := by
  obtain ⟨D,hd,hc⟩ := h
  intro m hm _ I J H R a f he hf b hb
  obtain ⟨n,l,P,Q,v,L,hs,hp,hL,hq,hc'⟩ := hc m hm f he hf b hb
  exact ⟨n,l,P,Q,v,L,hs,hp,hL,hq,to_moves hc' fun i _ => hd.sign i⟩

theorem lefschetz_of_geometry {q : U d} (c : Context s o) (g : Direction B q)
    (hf : GeometricFlips p) :
    StrongLefschetz p g ∧ ∀ m ≤ d, HL p m ∧ HR p m :=
  lefschetz_of_flip c g hf.flip

theorem stanley_of_geometry (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) (hd : 0 < d) :
    ∃ (o : Fin d → ℝ) (B : TopFan s o) (p : ChamberPolar B.D)
      (q : U d) (hq : Direction B q),
      GeometricFlips p → StrongLefschetz p hq ∧ HR p d ∧
        (∀ k < d/2, h s k ≤ h s (k+1)) ∧
        ∀ I J : Finset (Idx d), ∀ (e : I ⊆ J) (e' : J ⊆ Star.slots d), J.card = I.card+1 →
          J.card ≤ d/2 → PolytopeEuler.g s J.card =
          (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p hq e e')) : ℤ) := by
  obtain ⟨o,c,p,q,hq,h⟩ := stanley_of_flip hc hi hd
  exact ⟨o,c,p,q,hq,fun hf => h hf.flip⟩

end AlgebraicLifting.GTheorem.McMullen
