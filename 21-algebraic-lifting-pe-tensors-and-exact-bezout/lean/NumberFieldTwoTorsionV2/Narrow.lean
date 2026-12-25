import NumberFieldTwoTorsion.ClassGroup
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV2
open NumberFieldTwoTorsion Module LinearMap

variable {A B X : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    [AddCommGroup X] [Module Bit X]

/-- The characters trivial on D-unit signatures are the dual of the sign quotient. -/
theorem signature_criterion (s : A →ₗ[Bit] B) :
    (∀ χ : Module.Dual Bit B, (∀ a, χ (s a) = 0) → χ = 0) ↔ Function.Surjective s := by
  rw [← LinearMap.dualMap_injective_iff]
  constructor
  · intro h
    apply ker_eq_bot.mp
    rw [eq_bot_iff]
    intro χ hχ
    exact h χ fun a => DFunLike.congr_fun (mem_ker.mp hχ) a
  · intro h χ hv
    apply h
    ext a
    exact hv a

theorem signature_defect [FiniteDimensional Bit A] [FiniteDimensional Bit B]
    (s : A →ₗ[Bit] B) (g : ℕ) (hd : finrank Bit A = finrank Bit B + g) :
    finrank Bit (ker s) = g + finrank Bit (ker (dualMap s)) := by
  have hr := s.finrank_range_add_finrank_ker
  have ht := s.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at ht
  omega

/-- A pair of characters, with both dyadic and old-place splitting already imposed. -/
def allowed {ι : Type} (sign : A →ₗ[Bit] (ι → Bit))
    (line : ι → Submodule Bit (Bit × Bit)) : Submodule Bit (A × A) where
  carrier := {x | ∀ i, (sign x.1 i,sign x.2 i) ∈ line i}
  add_mem' := by
    intro x y hx hy i
    simpa using (line i).add_mem (hx i) (hy i)
  zero_mem' := by intro i; simp; exact (line i).zero_mem
  smul_mem' := by
    intro t x hx i
    simpa using (line i).smul_mem t (hx i)

theorem real_lower_bound {ι : Type} [FiniteDimensional Bit A] [FiniteDimensional Bit X]
    (s : A →ₗ[Bit] (ι → Bit)) (line : ι → Submodule Bit (Bit × Bit))
    (j : A × A →ₗ[Bit] X) (hi : Function.Injective j)
    (Z : Submodule Bit X) (h : ∀ x y, (∀ i, (s x i,s y i) ∈ line i) → j (x,y) ∈ Z) :
    finrank Bit (allowed s line) ≤ finrank Bit Z := by
  have hr : range (j.domRestrict (allowed s line)) ≤ Z := by
    rintro _ ⟨⟨⟨x,y⟩,hx⟩,rfl⟩
    exact h x y hx
  have hin : Function.Injective (j.domRestrict (allowed s line)) :=
    fun _ _ he => Subtype.ext (hi he)
  simpa only [finrank_range_of_inj hin] using Submodule.finrank_mono hr

/-- On the span of a totally negative class the two real conditions intersect literally. -/
theorem negative_pair (s : A →ₗ[Bit] (Fin 2 → Bit)) (u : A) (hu : ∀ i, s u i = 1)
    (l : Fin 2 → Submodule Bit (Bit × Bit)) (a b : Bit) :
    (a • u,b • u) ∈ allowed s l ↔ (a,b) ∈ l 0 ⊓ l 1 := by
  change (∀ i, (s (a • u) i, s (b • u) i) ∈ l i) ↔ _
  simp [Fin.forall_fin_two, hu]

/-- A single new scalar unknown per additional prime, with at most one new equation.
This is the diagonal obstruction when the complementary root product is a square. -/
theorem diagonal_survives [FiniteDimensional Bit A] [FiniteDimensional Bit B]
    [FiniteDimensional Bit X] (old : A →ₗ[Bit] B) (t : ℕ)
    (more : A × Characters t →ₗ[Bit] Characters t) (j : A × Characters t →ₗ[Bit] X)
    (hi : Function.Injective j) (Z : Submodule Bit X)
    (h : ∀ x, old x.1 = 0 → more x = 0 → j x ∈ Z) :
    finrank Bit A ≤ finrank Bit B + finrank Bit Z := by
  let f := (old.comp (fst Bit A (Characters t))).prod more
  have hl : range (j.domRestrict (ker f)) ≤ Z := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    have hh : (old x.1,more x) = (0,0) := mem_ker.mp hx
    exact h x (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  have hin : Function.Injective (j.domRestrict (ker f)) :=
    fun _ _ he => Subtype.ext (hi he)
  have hh := Submodule.finrank_mono hl
  rw [finrank_range_of_inj hin] at hh
  have hf := f.finrank_range_add_finrank_ker
  have hr := (range f).finrank_le
  rw [finrank_prod] at hf hr
  omega

/-- Extending the kernel by one independent real row increases dimension by at most one. -/
theorem real_step [FiniteDimensional Bit X] (Y : Submodule Bit X) (l : X →ₗ[Bit] Bit) :
    finrank Bit Y ≤ finrank Bit (ker (l.domRestrict Y)) + 1 := by
  have h := (l.domRestrict Y).finrank_range_add_finrank_ker
  have k := (range (l.domRestrict Y)).finrank_le
  rw [Module.finrank_self] at k
  omega

end NumberFieldTwoTorsionV2
