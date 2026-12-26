import AlgebraicLifting.GTheorem.Balance

/-! Specialize the face induction to the simple central facet and the
actual support multiplication maps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}
variable {I J H R : Finset (Idx d)} {j : Idx d} {a : Word d (Index s)}
variable {T : Type} [Fintype T]
variable {p : ChamberPolar B.D} {A : T → Tuple d (Index s)} {x : T → ℝ}

variable {q : U d} {K : Finset (Idx d)}

theorem central_frame (h : I ⊆ K) (hK : K ⊆ Star.slots d) (he : I.card + K.card = d) :
    Frame I {0} (K \ I) (Star.slots d \ K) := by
  have hz := slot_zero hK
  refine ⟨by simp [slot_zero (Subset.trans h hK)],disjoint_sdiff,
    by simp [hz],?_,?_⟩
  · ext i
    simp only [Finset.mem_sdiff,mem_union,mem_univ,mem_singleton,slots_mem]
    have hh : i ∈ I → i ∈ K := fun e => h e
    tauto
  rw [card_sdiff_of_subset hK,slots_card]
  omega

def middle (s : Finset (Fin d → ℝ)) : Word d (Index s) := fun _ => some none

theorem middle_face (B : TopFan s o) : FreeFace B {0} (middle s) := by
  obtain ⟨y,hy,h⟩ := B.D.facet B.mem (some none)
  refine ⟨by simp [Set.injOn_singleton],y,?_,?_⟩
  · intro i
    by_cases hi : i = some none
    · exact hi.symm ▸ hy.le
    exact (h i hi).le
  exact fun _ _ => hy

theorem central_test (c : Context s o) (W : B.Test) : W.val 0 = atom (some none) := by
  obtain ⟨i,hi,he⟩ := W.property
  cases i with
  | none => exact he
  | some i =>
    rw [c.hull] at hi
    exact (c.out _ i.property hi).elim

theorem strong_of_HL (c : Context s o) (g : Direction B q) (hl : HL p d) :
    StrongLefschetz p g := by
  intro I K h hK he
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.property
  let A (t : B.layer q I.card) := atoms (orderWord I
    (B.negative q t) (mem_filter.mp t.property).2.symm)
  have comp (W : B.Test) : input p A I x W.val = y.val W := by
    rw [← hx,Finset.sum_apply]
    rfl
  have hz : ZeroOn p A I {0} (K \ I) (middle s) x := by
    intro W hw hh
    let V : B.Test := ⟨W,none,B.centre_mem,hw 0 (mem_singleton_self _)⟩
    have eq : input p A I x W = input p A I x (freeze B hK V).val := by
      refine sum_congr rfl fun t _ => congrArg (x t * ·) (congrArg p.T ?_)
      funext i
      by_cases hi : i ∈ I
      · rw [piecewise_eq_of_mem _ _ _ hi,piecewise_eq_of_mem _ _ _ hi]
      rw [piecewise_eq_of_notMem _ _ _ hi,piecewise_eq_of_notMem _ _ _ hi]
      change W i = K.piecewise (fun _ => B.h) W i
      by_cases h' : i ∈ K
      · rw [piecewise_eq_of_mem _ _ _ h',hh i (mem_sdiff.mpr ⟨h',hi⟩)]
      rw [piecewise_eq_of_notMem _ _ _ h']
    rw [eq,comp]
    exact congrFun (congrArg Subtype.val hy) V
  have hc : 2*I.card + (K \ I).card = d := by
    rw [card_sdiff_of_subset h]
    have := card_le_card h
    omega
  have H := hl A (central_frame h hK he) hc (middle_face B) x hz
  apply Subtype.ext
  funext W
  rw [← comp]
  exact H W.val (fun i hi => (mem_singleton.mp hi).symm ▸ central_test c W) (by simp)

theorem strong_of_signature (c : Context s o) (g : Direction B q)
    (step : ∀ m ≤ d, HL p m → HR p m) :
    StrongLefschetz p g ∧ HR p d :=
  ⟨strong_of_HL c g (by_dimension p step d le_rfl).1,(by_dimension p step d le_rfl).2⟩

end AlgebraicLifting.GTheorem.McMullen
