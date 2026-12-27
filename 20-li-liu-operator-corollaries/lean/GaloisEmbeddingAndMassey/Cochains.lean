import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Cohomology

variable (G R : Type*) [Group G] [TopologicalSpace G] [CommRing R]

abbrev C1 := LocallyConstant G R
abbrev C2 := LocallyConstant (G × G) R

/-- Trivial discrete coefficients. We take the negative of the usual first differential. -/
def cycles : AddSubgroup (C2 G R) where
  carrier := {c | ∀ g h k, c (g,h) + c (g*h,k) = c (g,h*k) + c (h,k)}
  zero_mem' := by intro g h k; simp
  add_mem' := by
    intro a b ha hb g h k
    simp only [LocallyConstant.add_apply]
    linear_combination ha g h k + hb g h k
  neg_mem' := by
    intro a ha g h k
    simp only [LocallyConstant.neg_apply]
    linear_combination -(ha g h k)

variable {G R}

def cup (a b : C1 G R) : C2 G R :=
  ⟨fun p => a p.1 * b p.2,
    (a.isLocallyConstant.comp_continuous continuous_fst).mul
      (b.isLocallyConstant.comp_continuous continuous_snd)⟩

omit [Group G] in
theorem cup_eval (a b : C1 G R) (g h : G) : cup a b (g,h) = a g * b h := rfl

omit [Group G] in
theorem cup_add_left (a b c : C1 G R) : cup (a + b) c = cup a c + cup b c := by
  apply LocallyConstant.ext
  intro p
  exact add_mul _ _ _

omit [Group G] in
theorem cup_add_right (a b c : C1 G R) : cup a (b + c) = cup a b + cup a c := by
  apply LocallyConstant.ext
  intro p
  exact mul_add _ _ _

variable [ContinuousMul G]

def δ : C1 G R →+ C2 G R where
  toFun a := ⟨fun p => a (p.1*p.2) - a p.1 - a p.2,
    ((a.isLocallyConstant.comp_continuous (continuous_fst.mul continuous_snd)).sub
      (a.isLocallyConstant.comp_continuous continuous_fst)).sub
      (a.isLocallyConstant.comp_continuous continuous_snd)⟩
  map_zero' := by apply LocallyConstant.ext; intro p; simp
  map_add' := by
    intro a b
    apply LocallyConstant.ext
    intro p
    simp only [LocallyConstant.coe_mk, LocallyConstant.add_apply]
    abel

theorem δ_eval (a : C1 G R) (g h : G) :
    δ a (g,h) = a (g*h) - a g - a h := rfl

def Closed (a : C1 G R) : Prop := δ a = 0

theorem closed_iff (a : C1 G R) : Closed a ↔ ∀ g h, a (g*h) = a g + a h := by
  constructor
  · intro ha g h
    have eq := congrArg (fun c : C2 G R => c (g,h)) ha
    simp only [δ_eval, LocallyConstant.zero_apply] at eq
    linear_combination eq
  · intro ha
    apply LocallyConstant.ext
    rintro ⟨g,h⟩
    simp [δ_eval, ha]

theorem boundary_cycle (a : C1 G R) : δ a ∈ cycles G R := by
  intro g h k
  simp only [δ_eval, mul_assoc]
  abel

/-- The second continuous cohomology group with trivial discrete coefficients. -/
abbrev H2 (G R : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G] [CommRing R] :=
  (cycles G R) ⧸ (δ.range.comap (cycles G R).subtype)

def cl (c : C2 G R) (hc : c ∈ cycles G R) : H2 G R :=
  QuotientAddGroup.mk' _ ⟨c,hc⟩

def Exact (c : C2 G R) : Prop := ∃ f : C1 G R, δ f = c

theorem cl_eq_zero {c : C2 G R} (hc : c ∈ cycles G R) : cl c hc = 0 ↔ Exact c :=
  QuotientAddGroup.eq_zero_iff _

theorem cl_eq {a b : C2 G R} (ha : a ∈ cycles G R) (hb : b ∈ cycles G R) :
    cl a ha = cl b hb ↔ Exact (a - b) :=
  QuotientAddGroup.eq_iff_sub_mem

theorem Exact.add {a b : C2 G R} (ha : Exact a) (hb : Exact b) : Exact (a + b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x+y, map_add δ x y⟩

theorem Exact.sub {a b : C2 G R} (ha : Exact a) (hb : Exact b) : Exact (a - b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x-y, map_sub δ x y⟩

theorem exact_iff_shift {a b : C2 G R} (h : Exact (a - b)) : Exact a ↔ Exact b := by
  constructor
  · intro ha
    simpa using ha.sub h
  · intro hb
    simpa using h.add hb

end Cohomology
end GaloisEmbeddingAndMassey
