import NumberFieldTwoTorsionV2.Menus
import NumberFieldTwoTorsionV2.Narrow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV2.Vertical
open NumberFieldTwoTorsion Module LinearMap

variable {A B X : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    [AddCommGroup X] [Module Bit X]

/-- Self-orthogonality turns the first projection into the exact vertical equation. -/
theorem vertical_iff (L : Submodule Bit (B × B)) (H : B → B → Bit) (d : B)
    (dual : ∀ y, (0,y) ∈ L ↔ ∀ w ∈ L, H w.1 y = 0)
    (proj : ∀ x, (∃ y, (x,y) ∈ L) ↔ x = 0 ∨ x = d)
    (hz : ∀ y, H 0 y = 0) (y : B) :
    (0,y) ∈ L ↔ H d y = 0 := by
  rw [dual]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (proj d).2 (Or.inr rfl)
    exact h (d,u) hu
  · rintro h ⟨x,u⟩ hu
    change H x y = 0
    rcases (proj x).1 ⟨u,hu⟩ with e|e
    · exact e.symm ▸ hz y
    · rw [e]
      exact h

variable [FiniteDimensional Bit A] [FiniteDimensional Bit B] [FiniteDimensional Bit X]

omit [FiniteDimensional Bit B] in
/-- The dyadic equations may depend on every extra prime variable.
Only their restriction to the original positive space costs rank. -/
theorem persistent {t r : ℕ} (old : A →ₗ[Bit] B) (extra : Characters t →ₗ[Bit] B)
    (more : A × Characters t →ₗ[Bit] Characters t)
    (j : A × Characters t →ₗ[Bit] X) (hi : Function.Injective j)
    (Z : Submodule Bit X) (hr : finrank Bit (range old) ≤ r)
    (h : ∀ x, old x.1 + extra x.2 = 0 → more x = 0 → j x ∈ Z) :
    finrank Bit A ≤ r + finrank Bit (range extra) + finrank Bit Z := by
  let g := old.coprod extra
  let f := g.rangeRestrict.prod more
  have hl : range (j.domRestrict (ker f)) ≤ Z := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    have hh : (g.rangeRestrict x,more x) = (0,0) := mem_ker.mp hx
    exact h x (congrArg Subtype.val (congrArg Prod.fst hh)) (congrArg Prod.snd hh)
  have hin : Function.Injective (j.domRestrict (ker f)) :=
    fun _ _ he => Subtype.ext (hi he)
  have hh := Submodule.finrank_mono hl
  rw [finrank_range_of_inj hin] at hh
  have hg : range g ≤ range old ⊔ range extra := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨old x, mem_range_self old x,
      extra y, mem_range_self extra y, rfl⟩
  have hu := Submodule.finrank_mono hg
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range old) (range extra)
  have hb := (range f).finrank_le
  rw [finrank_prod] at hb
  have hf := f.finrank_range_add_finrank_ker
  rw [finrank_prod] at hf
  omega

/-- With a full dyadic row for each place the narrow defect survives all added primes. -/
theorem defect {t g c : ℕ} (hd : finrank Bit A = g + c)
    (old : A × Characters t →ₗ[Bit] Characters g)
    (more : A × Characters t →ₗ[Bit] Characters t)
    (j : A × Characters t →ₗ[Bit] X) (hi : Function.Injective j)
    (Z : Submodule Bit X)
    (h : ∀ x, old x = 0 → more x = 0 → j x ∈ Z) :
    c ≤ finrank Bit Z := by
  let f := old.prod more
  have hl : range (j.domRestrict (ker f)) ≤ Z := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    have hh : (old x,more x) = (0,0) := mem_ker.mp hx
    exact h x (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  have hin : Function.Injective (j.domRestrict (ker f)) :=
    fun _ _ he => Subtype.ext (hi he)
  have hh := Submodule.finrank_mono hl
  rw [finrank_range_of_inj hin] at hh
  have hf := f.finrank_range_add_finrank_ker
  have hr := (range f).finrank_le
  rw [finrank_prod] at hf hr
  have eq : finrank Bit (Characters g) = g := by simp [Characters]
  rw [eq] at hr
  omega

omit [FiniteDimensional Bit B] [FiniteDimensional Bit X] in
/-- Independent rows give the matching upper bound when the first coordinate vanishes. -/
theorem sharp (S : Submodule Bit X) (old : A →ₗ[Bit] B)
    (j : S ≃ₗ[Bit] ker old) :
    finrank Bit S + finrank Bit (range old) = finrank Bit A := by
  rw [j.finrank_eq, add_comm, finrank_range_add_finrank_ker]

open NumberFieldTwoTorsionV2.Menus

theorem quartic_signs :
    (space [15,13,9,3]).length = 16 ∧
    (List.range 16).all (fun i => (space [15,13,9,3]).contains i) = true ∧
    (space [15,13,9]).contains 3 = false := by
  decide +kernel

/-- The first dyadic place is zero on the two positive generators.
All four second-place rows leave at least one dimension. -/
theorem quartic_survives (r : Fin 4) :
    2 ≤ ((List.range 4).filter fun i =>
      ((i % 2) * (r.val % 2) + (i / 2) * (r.val / 2)) % 2 == 0).length := by
  fin_cases r <;> decide +kernel

end NumberFieldTwoTorsionV2.Vertical
