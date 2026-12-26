import AlgebraicLifting.GTheorem.Transport

/-! The remaining geometric input is a family of regular charts through
the flips, with coordinates on the final primitive space. The existence
of these charts is a hypothesis, including nonsingularity at reduced walls. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}

def WallData (p : ChamberPolar B.D) : Prop :=
  ∀ m ≤ d, HL p m →
  ∀ {T : Type} [Fintype T] (A : T → Tuple d (Index s))
    {I J H R : Finset (Idx d)} {a : Word d (Index s)}, Frame I J H R →
    2 * I.card + H.card = m → FreeFace B J a →
    ∀ b, Set.BijOn b (R : Set (Idx d)) (I : Set (Idx d)) →
    ∃ (V : Chart) (L : (T → ℝ) →ₗ[ℝ] E V.1),
      Relation.ReflTransGen Crossing start V ∧
      (∀ v, ∃ x, Primitive p A I J H R a x ∧ L x = v) ∧
      ∀ x, Primitive p A I J H R a x →
        (L x = 0 ↔ ZeroOn p A I J ∅ a x) ∧ V.2 (L x) (L x) = signed p A I J H a x b

theorem WallData.step {p : ChamberPolar B.D} (h : WallData p) :
    ∀ m ≤ d, HL p m → HR p m := by
  intro m hm hl T _ A I J H R a f e hf x hx hn b hb
  obtain ⟨V,L,hc,_,hL⟩ := h m hm hl A f e hf b hb
  obtain ⟨he,hu⟩ := hL x hx
  rw [← hu]
  exact transport hc _ (mt he.mp hn)

theorem lefschetz_of_wall_data {q : U d} (c : Context s o) (g : Direction B q)
    {p : ChamberPolar B.D} (hw : WallData p) :
    StrongLefschetz p g ∧ ∀ m ≤ d, HL p m ∧ HR p m :=
  ⟨(strong_of_signature c g hw.step).1,by_dimension p hw.step⟩

theorem real_reduction (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) (hd : 0 < d) :
    ∃ (o : Fin d → ℝ) (B : TopFan s o) (p : ChamberPolar B.D)
      (q : U d) (hq : Direction B q),
      WallData p → StrongLefschetz p hq ∧ HR p d ∧
        (∀ k < d/2, h s k ≤ h s (k+1)) ∧
        ∀ I J : Finset (Idx d), ∀ (e : I ⊆ J) (e' : J ⊆ Star.slots d), J.card = I.card+1 →
          J.card ≤ d/2 → PolytopeEuler.g s J.card =
          (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p hq e e')) : ℤ) := by
  obtain ⟨o,c,B,p,q,hq,_,hr⟩ := stanley_reduction hc hi hd
  refine ⟨o,B,p,q,hq,fun hw => ?_⟩
  obtain ⟨hl,hhr⟩ := strong_of_signature c hq hw.step
  exact ⟨hl,hhr,hr hl⟩

end AlgebraicLifting.GTheorem.McMullen
