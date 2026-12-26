import AlgebraicLifting.GTheorem.RankFlip

/-! The flip hypothesis refers only to the two full volume forms. No primitive coordinates or primitive sign enter it. -/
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
variable {T : Type} [Fintype T]
variable {p : ChamberPolar B.D} {A : T → Tuple d (Index s)} {x : T → ℝ}

/-- Fix the incident facets and the support factors before pairing the two copies. -/
def remaining (B : TopFan s o) (J H : Finset (Idx d)) (a : Word d (Index s))
    (W : Tuple d (Index s)) : Tuple d (Index s) :=
  J.piecewise (atoms a) (H.piecewise (fun _ => B.h) W)

def FlipLemma (p : ChamberPolar B.D) : Prop :=
  ∀ m ≤ d, HL p m →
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
      Relation.ReflTransGen (Move I.card) 0 (diagonal P,Q)

variable {n l : ℕ} {P : Form n} {Q : SquareForm l}
variable {v : Tuple d (Index s) → E n} {L : E l →ₗ[ℝ] E n} {b : Idx d → Idx d}

def represent (A : T → Tuple d (Index s)) (x : T → ℝ)
    (v : Tuple d (Index s) → E n) (b : Idx d → Idx d) :=
  ∑ t, x t • v (A t ∘ b)

theorem represent_eval
    (hp : ∀ U W, P (v (U ∘ b)) (v W) =
        (-1:ℝ)^I.card * p.T (I.piecewise U (remaining B J H a W)))
    (W : Tuple d (Index s)) :
    P (represent A x v b) (v W) =
      (-1:ℝ)^I.card * input p A I x (remaining B J H a W) := by
  rw [represent,map_sum,LinearMap.sum_apply,input,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,hp (A t) W,mul_left_comm]

theorem represent_diagonal
    (eval : ∀ W, P (represent A x v b) (v W) =
      (-1:ℝ)^I.card * input p A I x (remaining B J H a W)) :
    P (represent A x v b) (represent A x v b) = signed p A I J H a x b := by
  let z := represent A x v b
  change P z (∑ t, x t • v (A t ∘ b)) = _
  rw [map_sum,signed,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul]
  change x t * P (represent A x v b) _ = _
  rw [eval _,mul_left_comm]
  rfl

theorem represent_primitive {z : E n}
    (eval : ∀ W, P z (v W) =
      (-1:ℝ)^I.card * input p A I x (remaining B J H a W))
    (hL : LinearMap.range L = Submodule.span ℝ (v '' {W | ∃ j ∈ R, W j = B.h}))
    (f : Frame I J H R) (hx : Primitive p A I J H R a x) : ∀ y, P z (L y) = 0 := by
  have hspan : LinearMap.range L ≤ LinearMap.ker (P z) := by
    rw [hL]
    apply Submodule.span_le.mpr
    rintro _ ⟨W,⟨j,hj,hw⟩,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker,eval]
    apply mul_eq_zero_of_right
    refine hx j hj (remaining B J H a W) ?_ ?_
    · intro i hi
      rw [remaining,piecewise_eq_of_mem _ _ _ hi]
      rfl
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [f.rest] at hj
      have hn' := (mem_sdiff.mp hj).2
      simp only [mem_union,not_or] at hn'
      rw [remaining,piecewise_eq_of_notMem _ _ _ hn'.1.2,
        piecewise_eq_of_notMem _ _ _ hn'.2,hw]
    rw [remaining,piecewise_eq_of_notMem _ _ _ (disjoint_right.mp f.jh hi),
      piecewise_eq_of_mem _ _ _ hi]
  exact fun y => hspan (LinearMap.mem_range_self L y)

theorem represent_nonzero {z : E n}
    (eval : ∀ W, P z (v W) =
      (-1:ℝ)^I.card * input p A I x (remaining B J H a W))
    (hn : ¬ ZeroOn p A I J H a x) : ¬ ∀ y, P z y = 0 := by
  intro hzero
  apply hn
  intro W hw hh
  have er : remaining B J H a W = W := by
    funext i
    by_cases hi : i ∈ J
    · rw [remaining,piecewise_eq_of_mem _ _ _ hi,hw _ hi]; rfl
    rw [remaining,piecewise_eq_of_notMem _ _ _ hi]
    by_cases hk : i ∈ H
    · rw [piecewise_eq_of_mem _ _ _ hk,hh i hk]
    rw [piecewise_eq_of_notMem _ _ _ hk]
  have h₀ := hzero (v W)
  rw [eval,er] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem FlipLemma.step (h : FlipLemma p) : ∀ m ≤ d, HL p m → HR p m := by
  intro m hm hl T _ A I J H R a f he hf x hx hn b hb
  obtain ⟨n,l,P,Q,v,L,hs,hp,hL,hq,hc⟩ := h m hm hl f he hf b hb
  let z := represent A x v b
  have ev : ∀ W, P z (v W) =
      (-1:ℝ)^I.card * input p A I x (remaining B J H a W) :=
    represent_eval (P := P) (v := v) (b := b) (I := I) (J := J) (H := H) (a := a)
      (p := p) (A := A) (x := x) hp
  have hd : P z z = signed p A I J H a x b :=
    represent_diagonal (P := P) (v := v) (b := b) (I := I) (J := J) (H := H) (a := a)
      (p := p) (A := A) (x := x) ev
  have hu : ∀ y, P z (L y) = 0 :=
    represent_primitive (z := z) (P := P) (v := v) (L := L) (I := I) (J := J)
      (H := H) (R := R) (a := a) (p := p) (A := A) (x := x) ev hL f hx
  have hz : ¬ ∀ y, P z y = 0 :=
    represent_nonzero (z := z) (P := P) (v := v) (I := I) (J := J) (H := H)
      (a := a) (p := p) (A := A) (x := x) ev (mt (hl A f he hf x) hn)
  have hi : sigNeg (diagonal P) = sigNeg Q :=
    flip_inertia (U := (diagonal P,Q)) (k := I.card) hc
  exact (primitive_of_index (B := P) (x := z) (Q := Q) hs L hq hi hu hz).trans_eq hd

theorem lefschetz_of_flip {q : U d} (c : Context s o) (g : Direction B q)
    (hf : FlipLemma p) :
    StrongLefschetz p g ∧ ∀ m ≤ d, HL p m ∧ HR p m :=
  ⟨(strong_of_signature c g hf.step).1,by_dimension p hf.step⟩

theorem stanley_of_flip (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) (hd : 0 < d) :
    ∃ (o : Fin d → ℝ) (B : TopFan s o) (p : ChamberPolar B.D)
      (q : U d) (hq : Direction B q),
      FlipLemma p → StrongLefschetz p hq ∧ HR p d ∧
        (∀ k < d/2, h s k ≤ h s (k+1)) ∧
        ∀ I J : Finset (Idx d), ∀ (e : I ⊆ J) (e' : J ⊆ Star.slots d), J.card = I.card+1 →
          J.card ≤ d/2 → PolytopeEuler.g s J.card =
          (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p hq e e')) : ℤ) := by
  obtain ⟨o,c,B,p,q,hq,_,hr⟩ := stanley_reduction hc hi hd
  refine ⟨o,B,p,q,hq,fun hf => ?_⟩
  obtain ⟨hl,hhr⟩ := strong_of_signature c hq hf.step
  exact ⟨hl,hhr,hr hl⟩

end AlgebraicLifting.GTheorem.McMullen
