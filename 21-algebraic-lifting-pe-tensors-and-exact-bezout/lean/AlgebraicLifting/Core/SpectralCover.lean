import AlgebraicLifting.Core.CosetBounds

noncomputable section
namespace AlgebraicLifting.Core.Spectrum
open Finset
open scoped Classical

variable {G S U : Type} [CommGroup G] [Fintype G] [DecidableEq G] [Fintype S]

def pull (T : G →* G) (χ : AddChar (Labels T) ℂ) : AddChar (Additive G) ℂ :=
  χ.compAddMonoidHom (MonoidHom.toAdditive (QuotientGroup.mk' T.range))

def covered (T : G →* G) : Finset (AddChar (Additive G) ℂ) :=
  (univ.erase (0 : AddChar (Labels T) ℂ)).image (pull T)

omit [Fintype G] [DecidableEq G] in
theorem pull_inj (T : G →* G) : Function.Injective (pull T) := by
  intro χ ψ e
  refine AddChar.ext _ _ fun a => ?_
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective T.range a.toMul
  rw [show a = label T z from congrArg Additive.ofMul hz.symm]
  exact (AddChar.ext_iff.mp e) (Additive.ofMul z)

def weight (x : S → G) (χ : AddChar (Additive G) ℂ) := ‖∑ s, χ (Additive.ofMul (x s))‖ ^ 2

theorem covered_sum (x : S → G) (T : G →* G) :
    ∑ χ ∈ covered T, weight x χ = energy (load (label T ∘ x)) := by
  rw [covered, sum_image (pull_inj T).injOn, energy]
  exact sum_congr rfl fun χ _ => by rw [load_coeff]; rfl

omit [DecidableEq G] in
theorem ambient_sum (x : S → G) (hx : Function.Injective x) :
    ∑ χ ∈ univ.erase (0 : AddChar (Additive G) ℂ), weight x χ =
      (Fintype.card S : ℝ) * (Fintype.card G - Fintype.card S : ℕ) := by
  let y := Additive.ofMul ∘ x
  have hy : Function.Injective y := Additive.ofMul.injective.comp hx
  have hs (a) : (load y a : ℝ) ^ 2 = load y a := by
    have ht : Subsingleton {s // y s = a} :=
      ⟨fun s t => Subtype.ext (hy (s.property.trans t.property.symm))⟩
    have h : load y a ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h <;> simp [h]
  have he : ∑ χ ∈ univ.erase (0 : AddChar (Additive G) ℂ), weight x χ =
      energy (load y) := by
    exact sum_congr rfl fun χ _ => by rw [load_coeff]; rfl
  rw [he,energyFormula, Fintype.card_additive, Nat.cast_sub (Fintype.card_le_of_injective x hx)]
  simp only [hs,← Nat.cast_sum,load_sum]
  ring

/-- A nonempty set and an explicit lower bound on the number of quotients
detecting each nontrivial ambient character. -/
theorem multiSubstitution [Fintype U] [Nonempty S] (x : S → G) (hx : Function.Injective x)
    (T : U → G →* G) (D : U → ℕ) (h : ∀ u z, hits x (T u) z ≤ D u)
    (l : ℕ) (hc : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 0 →
      l ≤ (univ.filter fun u => χ ∈ covered (T u)).card) :
    l * (Fintype.card G - Fintype.card S) ≤ ∑ u, loss (T u) (D u) (Fintype.card S) := by
  let V := univ.erase (0 : AddChar (Additive G) ℂ)
  have h1 : (l : ℝ) * ∑ χ ∈ V, weight x χ ≤ ∑ u, ∑ χ ∈ covered (T u), weight x χ := by
    calc
      _ ≤ ∑ χ ∈ V, ∑ u, if χ ∈ covered (T u) then weight x χ else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun χ hχ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc χ (mem_erase.mp hχ).1)
          (sq_nonneg _)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun u _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun χ hχ => (mem_filter.mp hχ).2) ?_
        exact fun _ _ _ => sq_nonneg _
  have h2 := h1.trans (sum_le_sum fun u _ => (covered_sum x (T u)).trans_le
    (spectralBounds (T u) x (h u)).2.2)
  unfold V at h2
  rw [ambient_sum x hx, mul_left_comm, ← mul_sum] at h2
  have h3 := le_of_mul_le_mul_left h2 (by exact_mod_cast (Fintype.card_pos (α := S)) :
    (0 : ℝ) < Fintype.card S)
  exact_mod_cast h3

end AlgebraicLifting.Core.Spectrum
