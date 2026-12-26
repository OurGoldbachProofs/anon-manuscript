import AlgebraicLifting.HStar.Stanley

/-! Unit cubes, lattice counts and Eulerian numerators. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

open scoped Pointwise

def cube (m : ℕ) : Set (Fin m → ℝ) := Set.Icc 0 1

theorem cube_count (m t : ℕ) : count (cube m) t = (t+1)^m := by
  by_cases ht : t = 0
  · rw [ht,count_zero (S := cube m) ⟨0,le_refl _,zero_le_one⟩]
    simp
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have he (z : Fin m → ℤ) : embedZ z ∈ (t : ℝ) • cube m ↔ ∀ j, 0 ≤ z j ∧ z j ≤ t := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',cube,← Set.pi_univ_Icc]
    simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,Pi.one_apply,embedGrid,le_inv_mul_iff₀ hp,inv_mul_le_iff₀ hp,mul_one,mul_zero]
    norm_cast
  let f (a : Fin m → Fin (t+1)) (j : Fin m) : ℤ := a j
  have hmem (a) : embedZ (f a) ∈ (t : ℝ) • cube m :=
    (he _).mpr (fun j => by unfold f; omega)
  let E (a : Fin m → Fin (t+1)) :
      {z : Fin m → ℤ // embedZ z ∈ (t : ℝ) • cube m} := ⟨f a,hmem a⟩
  have hb : Function.Bijective E := by
    constructor
    · intro a b hab
      funext j
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun (congrArg Subtype.val hab) j)
    intro z
    have hz := (he z.val).mp z.property
    refine ⟨fun j => ⟨(z.val j).toNat,by have := hz j; omega⟩,Subtype.ext ?_⟩
    exact funext fun j => Int.toNat_of_nonneg (hz j).1
  rw [count,← Nat.card_eq_of_bijective E hb,Nat.card_fun,Nat.card_fin,Nat.card_fin]

theorem cube_hull (m : ℕ) : IntegralHull (cube m) := by
  let V := fun v : Fin m → Bool => fun j => if v j then (1:ℤ) else 0
  let T := fun _ : Fin m => ({0,1} : Set ℝ)
  have he : embedZ '' Set.range V = Set.univ.pi T := by
    ext x
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩ j _
      by_cases h : v j <;> simp [V,T,h,embedGrid]
    intro hx
    refine ⟨_,⟨fun j => decide (x j = 1),rfl⟩,?_⟩
    funext j
    rcases (show x j = 0 ∨ x j = 1 from hx j (Set.mem_univ _)) with h|h <;>
      simp [V,h,embedGrid]
  refine ⟨_,Set.finite_range V,?_⟩
  rw [he,convexHull_pi,cube,← Set.pi_univ_Icc]
  simp [T,convexHull_pair]

theorem cube_dim (m : ℕ) : dim (cube m) = m := by
  have hi : (interior (cube m)).Nonempty := by
    rw [cube,← Set.pi_univ_Icc,interior_pi_set Set.finite_univ]
    exact ⟨fun _ => 1/2,fun i _ => by norm_num [interior_Icc]⟩
  exact (full_dim (convex_Icc _ _) hi).trans (Fintype.card_fin _)

def powerSum (m : ℕ) : PowerSeries ℝ := PowerSeries.mk fun k => ((k : ℝ)+1)^m

theorem cube_series (m : ℕ) :
    powerSum m * (1 - PowerSeries.X) ^ (m+1) = (hStar (cube m) : PowerSeries ℝ) := by
  have h := (relative (cube_hull m) ⟨0,le_refl _,zero_le_one⟩).closed
  simpa [series,cube_dim,cube_count,powerSum] using h

end AlgebraicLifting.HStar
