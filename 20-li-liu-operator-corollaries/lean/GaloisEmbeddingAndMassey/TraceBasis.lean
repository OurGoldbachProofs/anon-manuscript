import GaloisEmbeddingAndMassey.TameTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.TameTrace

open Cohomology

variable {G F I : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [Field F]
    {y : G} {χ : I → C1 G F}

def Spans (χ : I → C1 G F) : Prop :=
  ∀ f, Closed f → f ∈ Submodule.span F (Set.range χ)

theorem first_of_basis (basis : Spans χ) (ev : ∀ i, χ i y = 0) : First y F := by
  intro f hf
  have sf := basis f hf
  clear hf
  induction sf using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ev i
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul c x _ h => simp [h]

def Based (y : G) (z : C2 G F) : Prop :=
  ∃ f, δ f = z ∧ f y = 0

theorem Based.zero : Based y (0 : C2 G F) := ⟨0,map_zero δ,rfl⟩

theorem Based.add {a b : C2 G F} (ha : Based y a) (hb : Based y b) : Based y (a+b) := by
  obtain ⟨f,rfl,h⟩ := ha
  obtain ⟨g,rfl,k⟩ := hb
  exact ⟨f+g,map_add δ f g,by simp [h,k]⟩

theorem Based.smul {a : C2 G F} (ha : Based y a) (t : F) : Based y (t • a) := by
  obtain ⟨f,rfl,h⟩ := ha
  refine ⟨t • f,?_,by simp [h]⟩
  apply LocallyConstant.ext
  rintro ⟨g,k⟩
  simp only [δ_eval,LocallyConstant.smul_apply,smul_eq_mul]
  ring

/-- Interpolate the primitives of the basis cups, including the diagonal. -/
theorem pair_of_basis (basis : Spans χ) (ev : ∀ i j, Based y (cup (χ i) (χ j)))
    (a b : C1 G F) (ha : Closed a) (hb : Closed b) : Based y (cup a b) := by
  have sa := basis a ha
  have sb := basis b hb
  clear ha hb
  induction sa using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction sb using Submodule.span_induction with
    | mem z hz => obtain ⟨j,rfl⟩ := hz; exact ev i j
    | zero =>
      rw [show cup (χ i) 0 = 0 by
        apply LocallyConstant.ext; rintro ⟨g,k⟩; simp [cup_eval]]
      exact Based.zero
    | add u v _ _ hu hv => rw [cup_add_right]; exact hu.add hv
    | smul t u _ hu =>
      rw [show cup (χ i) (t • u) = t • cup (χ i) u by
        apply LocallyConstant.ext
        rintro ⟨g,k⟩
        simp only [cup_eval,LocallyConstant.smul_apply,smul_eq_mul]
        ring]
      exact hu.smul t
  | zero =>
    rw [show cup 0 b = 0 by
      apply LocallyConstant.ext; rintro ⟨g,k⟩; simp [cup_eval]]
    exact Based.zero
  | add u v _ _ hu hv => rw [cup_add_left]; exact hu.add hv
  | smul t u _ hu =>
    rw [show cup (t • u) b = t • cup u b by
      apply LocallyConstant.ext
      rintro ⟨g,k⟩
      simp only [cup_eval,LocallyConstant.smul_apply,smul_eq_mul]
      ring]
    exact hu.smul t

theorem tests_of_basis (basis : Spans χ) (h : ∀ i, χ i y = 0)
    (ev : ∀ i j, Based y (cup (χ i) (χ j))) : First y F ∧ Second y F := by
  have first := first_of_basis basis h
  refine ⟨first,?_⟩
  intro a b c d u ha hb hc hd e
  obtain ⟨g,hg,hgy⟩ := (pair_of_basis basis ev a b ha hb).add
    (pair_of_basis basis ev c d hc hd)
  exact (eq_at first (e.trans hg.symm)).trans hgy

end GaloisEmbeddingAndMassey.TameTrace
