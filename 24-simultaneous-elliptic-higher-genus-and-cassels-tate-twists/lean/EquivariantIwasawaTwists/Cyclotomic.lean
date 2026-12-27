import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists.Cyclotomic
open Finset Module Polynomial

variable {G D : Type} [Group G] [CommGroup D]

/-- Raising a residual witness to a power of the characteristic removes
a finite cyclotomic constraint without creating fixed vectors. -/
theorem raise {R : Type} [Ring R] (p n : ℕ) [ExpChar R p]
    (ρ : G →* R) (χ : G →* D) (g : G) (h : χ g ^ p ^ n = 1)
    (good : IsUnit (1 - ρ g)) :
    χ (g ^ p ^ n) = 1 ∧ IsUnit (1 - ρ (g ^ p ^ n)) := by
  have e := good.pow (p^n)
  rw [sub_pow_expChar_pow_of_commute p n (Commute.one_left _), one_pow] at e
  exact ⟨by rw [map_pow,h], by rw [map_pow]; exact e⟩

def word (w : List (G × G)) : G :=
  (w.map (fun t => t.1 * t.2 * t.1⁻¹ * t.2⁻¹)).prod

theorem commutator (χ : G →* D) (g : G) (w : List (G × G)) :
    χ (g * word w) = χ g := by
  suffices h : χ (word w) = 1 by rw [map_mul,h,mul_one]
  induction w with
  | nil => simp [word]
  | cons t w ih =>
    change χ (t.1 * t.2 * t.1⁻¹ * t.2⁻¹ * word w) = 1
    rw [map_mul, ih, mul_one]
    simp only [map_mul,map_inv]
    rw [mul_right_comm (χ t.1) (χ t.2), mul_inv_cancel, one_mul, mul_inv_cancel]

variable {k V : Type} [Field k] [DecidableEq k] [AddCommGroup V] [Module k V]

/-- A nonzero finite-group function with a factorization of its translate
matrix through V has support of relative size at least 1 / dim V. -/
theorem support [Fintype G] [FiniteDimensional k V] (f : G → k)
    (v : G → V) (l : G → (V →ₗ[k] k))
    (coeff : ∀ u x, l x (v u) = f (u*x)) (nz : ∃ g, f g ≠ 0) :
    Fintype.card G ≤ finrank k V * (univ.filter fun g => f g ≠ 0).card := by
  classical
  obtain ⟨ι,a,inj,sp,ind⟩ := exists_linearIndependent' k v
  let _ := Fintype.ofInjective a inj
  let s := univ.filter fun g => f g ≠ 0
  let pieces := fun i => s.map (Equiv.mulLeft (a i)⁻¹).toEmbedding
  have all : (univ.biUnion pieces) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hit : ∃ i, f (a i*x) ≠ 0 := by
      by_contra! no
      obtain ⟨g,hg⟩ := nz
      have sub : Submodule.span k (Set.range v) ≤ LinearMap.ker (l x) := by
        rw [← sp, Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        change l x (v (a i)) = 0
        rw [coeff, no]
      have e := LinearMap.mem_ker.mp
        (sub (Submodule.subset_span (Set.mem_range_self (f := v) (g*x⁻¹))))
      rw [coeff, inv_mul_cancel_right] at e
      exact hg e
    obtain ⟨i,hi⟩ := hit
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨a i*x,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    · exact inv_mul_cancel_left (a i) x
  calc
    Fintype.card G = (univ.biUnion pieces).card := by rw [all,card_univ]
    _ ≤ ∑ i, (pieces i).card := card_biUnion_le
    _ = Fintype.card ι * s.card := by simp [pieces]
    _ ≤ _ := Nat.mul_le_mul_right _ ind.fintype_card_le_finrank

/-- The contact determinant can vanish at most r times on the line. -/
theorem line [Fintype k] (f : k[X]) (r : ℕ) (nr : f ≠ 0) (deg : f.natDegree ≤ r) :
    Fintype.card k ≤ r + (univ.filter fun a => f.eval a ≠ 0).card := by
  have sub : (univ.filter fun a => f.eval a = 0) ⊆ f.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots nr).mpr (mem_filter.mp hx).2)
  have h := (card_le_card sub).trans (f.roots.toFinset_card_le.trans
    ((card_roots' f).trans deg))
  have e := card_filter_add_card_filter_not (s := univ) (fun a => f.eval a = 0)
  rw [card_univ] at e
  exact e.symm.le.trans (Nat.add_le_add_right h _)

/-- A contact line realized by commutators stays in the same abelian fiber. -/
theorem repair [Fintype k] (χ : G →* D) (g : G) (w : k → List (G × G))
    (test : G → k) (f : k[X]) (nz : f ≠ 0) (small : f.natDegree < Fintype.card k)
    (read : ∀ x, test (g * word (w x)) = f.eval x) :
    ∃ h, χ h = χ g ∧ test h ≠ 0 := by
  have bound := line f _ nz le_rfl
  have pos : 0 < (univ.filter fun x => f.eval x ≠ 0).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact ⟨_,commutator χ g (w x),by rw [read]; exact (mem_filter.mp hx).2⟩

end EquivariantIwasawaTwists.Cyclotomic
