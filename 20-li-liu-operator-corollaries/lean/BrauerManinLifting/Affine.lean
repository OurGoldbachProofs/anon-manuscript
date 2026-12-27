import BrauerManinLifting.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Affine
open Module Submodule
variable {K E I : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype I]

/-- Exact Minkowski sum, including a possibly empty index set of places. -/
def totals (a : I → E) (V : I → Submodule K E) : Set E :=
  {t | ∃ x : I → E, (∀ i, x i - a i ∈ V i) ∧ ∑ i, x i = t}

theorem translate (a : I → E) (V : I → Submodule K E) (t : E) :
    t ∈ totals a V ↔ t - ∑ i, a i ∈ iSup V := by
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => mem_iSup_of_mem i (h i)
  intro h
  obtain ⟨f,mem,eq⟩ := (mem_iSup_iff_exists_finsupp V _).mp h
  rw [Finsupp.sum_fintype _ _ (by simp)] at eq
  exact ⟨fun i => f i + a i, fun i => by simpa using mem i,
    by rw [Finset.sum_add_distrib,eq,sub_add_cancel]⟩

theorem zero (a : I → E) (V : I → Submodule K E) :
    0 ∈ totals a V ↔ (∑ i, a i) ∈ iSup V := by
  simp [translate]

theorem obstruction (a : I → E) (V : I → Submodule K E) :
    0 ∉ totals a V ↔
    ∃ f : Dual K E, f ∈ (iSup V).dualAnnihilator ∧ ∑ i, f (a i) = 1 := by
  rw [zero]
  constructor
  · intro h
    have nz : (iSup V).mkQ (∑ i, a i) ≠ 0 := by
      rwa [mkQ_apply,Ne,Quotient.mk_eq_zero]
    obtain ⟨f,one⟩ := Module.Projective.exists_dual_eq_one K nz
    refine ⟨f.comp (iSup V).mkQ, (mem_dualAnnihilator _).mpr ?_,?_⟩
    · intro x hx
      rw [LinearMap.comp_apply,mkQ_apply,(Quotient.mk_eq_zero _).mpr hx,map_zero]
    rw [← map_sum]
    exact one
  rintro ⟨f,h,e⟩ k
  rw [← map_sum,(mem_dualAnnihilator _).mp h _ k] at e
  exact zero_ne_one e

theorem duality (a : I → E) (V : I → Submodule K E) :
    0 ∈ totals a V ↔ ∀ f : Dual K E, f ∈ (iSup V).dualAnnihilator →
      ∑ i, f (a i) = 0 := by
  constructor
  · intro h f hf
    rw [← map_sum]
    exact (mem_dualAnnihilator _).mp hf _ ((zero a V).mp h)
  intro h
  by_contra bad
  obtain ⟨f,hf,e⟩ := (obstruction a V).mp bad
  exact zero_ne_one ((h f hf).symm.trans e)

theorem full (a : I → E) (V : I → Submodule K E) (h : iSup V = ⊤) :
    totals a V = Set.univ := by
  ext t
  simp [translate,h]

theorem cardinal {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (a : I → W) (V : I → Submodule (ZMod p) W) :
    Nat.card ↥(totals a V) = p ^ finrank (ZMod p) ↥(iSup V) := by
  let t := ∑ i, a i
  let f : ↥(iSup V) → W := fun v => v.val + t
  have inj : Function.Injective f := fun x y h => Subtype.ext (add_right_cancel h)
  have eq : totals a V = Set.range f := by
    ext x
    rw [translate]
    constructor
    · intro h
      exact ⟨⟨x-t,h⟩,sub_add_cancel x t⟩
    rintro ⟨y,rfl⟩
    change y.val + t - t ∈ iSup V
    rw [add_sub_cancel_right]
    exact y.property
  rw [eq,← Nat.card_congr (Equiv.ofInjective f inj),
    Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]

theorem soluble {A : Type} [TopologicalSpace A] (M : Model A E) (a : I → E)
    (V : I → Submodule K E) (localData : Set.range M.total = totals a V)
    (dense : Density M) : M.diagonal.Nonempty ↔ (∑ i, a i) ∈ iSup V := by
  rw [← closure_nonempty_iff,dense,← zero,← localData]
  exact Iff.rfl

theorem single (s : I → Set (ZMod 2)) (v : I) (both : s v = Set.univ)
    (live : ∀ i, (s i).Nonempty) :
    ∃ x : I → ZMod 2, (∀ i, x i ∈ s i) ∧ ∑ i, x i = 0 := by
  classical
  choose f hf using live
  let t := ∑ i, f i
  refine ⟨fun i => f i - if i = v then t else 0,fun i => ?_,?_⟩
  · by_cases e : i = v
    · simp [e,both]
    simpa [e] using hf i
  rw [Finset.sum_sub_distrib]
  simp [t]

end Affine

end BrauerManinLifting
