import Mathlib

/-! # Equivariant permutation terms

A finite p-group acts by conjugating a permutation by simultaneous right
translations. Orbit cancellation in characteristic p leaves precisely
the permutations of the free P-set commuting with right translation.
-/

noncomputable section
namespace AlgebraicLifting.OddTensor.GroupAlgebra

open Matrix Finset Equiv

variable {p : ℕ} [Fact p.Prime] {P I J : Type} [Group P]

/-- Parameterize the surviving terms of any invariant sum. -/
theorem orbit_sum {X Y : Type} [Fintype X] [Fintype Y] [MulAction P X] (hP : IsPGroup p P)
    (f : X → ZMod p) (hf : ∀ g : P, ∀ x, f (g • x) = f x)
    (b : Y → X) (hb : Function.Injective b) (hs : Set.range b = MulAction.fixedPoints P X) :
    ∑ x, f x = ∑ y, f (b y) := by
  classical
  let s := univ.filter (fun x : X => x ∉ MulAction.fixedPoints P X)
  let q := MulAction.orbit P (α := X)
  have zero : ∑ x ∈ s, f x = 0 := by
    rw [← sum_fiberwise_of_maps_to (g := q) (t := s.image q)
      (fun i hi => mem_image_of_mem q hi)]
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hn := (mem_filter.mp hx).2
    have ne : Fintype.card ↥(q x) ≠ 1 :=
      mt MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr hn
    have eq : s.filter (fun y => q y = q x) = (q x).toFinset := by
      ext y
      simp only [s, mem_filter, mem_univ, true_and, Set.mem_toFinset]
      constructor
      · exact fun h => MulAction.orbit_eq_iff.mp h.2
      · intro hy
        have he : q y = q x := MulAction.orbit_eq_iff.mpr hy
        refine ⟨mt MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mp ?_, he⟩
        change Fintype.card ↥(q y) ≠ 1
        rw [he]
        exact ne
    rw [eq, sum_congr rfl (g := fun _ => f x) (fun y hy => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hy)
      exact hf g x), sum_const, nsmul_eq_mul, Set.toFinset_card]
    obtain ⟨k, hk⟩ := hP.card_orbit x
    rw [Nat.card_eq_fintype_card] at hk
    have hkn : k ≠ 0 := by
      intro hk'
      exact ne (hk.trans (by rw [hk', pow_zero]))
    rw [show Fintype.card ↥(q x) = p ^ k from hk,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ hkn), zero_mul]
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ MulAction.fixedPoints P X) f,
    zero, add_zero]
  have he : univ.filter (fun x => x ∈ MulAction.fixedPoints P X) = univ.image b := by
    ext x
    simp [← hs]
  rw [he, sum_image hb.injOn]

/-- An equivariant permutation is given by a base permutation and one
independent left translation on each fibre. -/
def wreath (u : Perm I × (I → P)) : Perm (I × P) :=
  (prodCongrLeft (fun _ : P => u.1) : Perm (I × P)) *
    prodCongrRight (fun i => Equiv.mulLeft (u.2 i))

theorem wreath_apply (u : Perm I × (I → P)) (i : I) (x : P) :
    wreath u (i, x) = (u.1 i, u.2 i * x) := rfl

theorem wreath_injective : Function.Injective (wreath (I := I) (P := P)) := by
  intro u v h
  have eq (i) : (u.1 i, u.2 i) = (v.1 i, v.2 i) := by
    simpa only [wreath_apply, mul_one] using DFunLike.congr_fun h (i, 1)
  exact Prod.ext (Perm.ext fun i => congrArg Prod.fst (eq i))
    (funext fun i => congrArg Prod.snd (eq i))

def translation (g : P) : Perm (I × P) := prodCongrRight (fun _ => Equiv.mulRight g)

def conjugate (g : P) (σ : Perm (I × P)) : Perm (I × P) :=
  (translation g)⁻¹ * σ * translation g

theorem conjugate_apply (g : P) (σ : Perm (I × P)) (i : I) (x : P) :
    conjugate g σ (i, x) = ((σ (i, x * g)).1, (σ (i, x * g)).2 * g⁻¹) := rfl

@[instance_reducible] def conjugation (P I : Type) [Group P] : MulAction P (Perm (I × P)) where
  smul := conjugate
  one_smul σ := by
    change conjugate (1 : P) σ = σ
    apply Perm.ext
    rintro ⟨i, x⟩
    simp [conjugate_apply]
  mul_smul a b σ := by
    change conjugate (a * b) σ = conjugate a (conjugate b σ)
    apply Perm.ext
    rintro ⟨i, x⟩
    simp [conjugate_apply, mul_assoc]

theorem wreath_range [Fintype I] :
    let _ := conjugation P I
    Set.range (wreath (I := I) (P := P)) = MulAction.fixedPoints P (Perm (I × P)) := by
  let _ := conjugation P I
  ext σ
  constructor
  · rintro ⟨u, rfl⟩ g
    change conjugate g (wreath u) = wreath u
    apply Perm.ext
    rintro ⟨i, x⟩
    simp [conjugate_apply, wreath_apply, ← mul_assoc]
  · intro h
    let a : I → I := fun i => (σ (i, 1)).1
    let b : I → P := fun i => (σ (i, 1)).2
    have eq (i : I) (x : P) : σ (i, x) = (a i, b i * x) := by
      have he : conjugate x σ (i, 1) = σ (i, 1) := DFunLike.congr_fun (h x) _
      rw [conjugate_apply, one_mul] at he
      apply Prod.ext
      · have hh := congrArg Prod.fst he
        exact hh
      · exact mul_inv_eq_iff_eq_mul.mp (congrArg Prod.snd he)
    have surj : Function.Surjective a := by
      intro j
      obtain ⟨⟨i, x⟩, hix⟩ := σ.surjective (j, 1)
      rw [eq i x] at hix
      exact ⟨i, congrArg Prod.fst hix⟩
    refine ⟨(Equiv.ofBijective a (Finite.surjective_iff_bijective.mp surj), b), ?_⟩
    exact Perm.ext fun ⟨i, x⟩ => (eq i x).symm

variable [Fintype P]

theorem prime_power_identity (hP : IsPGroup p P) (a : ZMod p) : a ^ Fintype.card P = a := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [Nat.card_eq_fintype_card] at hk
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem sign_translation [DecidableEq P] (hP : IsPGroup p P) (g : P) :
    ((Perm.sign (Equiv.mulLeft g) : ℤ) : ZMod p) = 1 := by
  let ρ : P →* Perm P := ⟨⟨Equiv.mulLeft, Equiv.mulLeft_one⟩, Equiv.mulLeft_mul⟩
  have he : Equiv.mulLeft g ^ Fintype.card P = 1 := by
    change ρ g ^ _ = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  rw [← prime_power_identity hP ((Perm.sign (Equiv.mulLeft g) : ℤ) : ZMod p), ← Int.cast_pow, ← Units.val_pow_eq_pow_val,
    ← map_pow, he, map_one, Units.val_one, Int.cast_one]

theorem sign_wreath [Fintype I] [DecidableEq I] [DecidableEq P] (hP : IsPGroup p P)
    (u : Perm I × (I → P)) :
    ((Perm.sign (wreath u) : ℤ) : ZMod p) = ((Perm.sign u.1 : ℤ) : ZMod p) := by
  rw [wreath, map_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight,
    Units.val_mul, Int.cast_mul, Units.coe_prod, Units.coe_prod, Int.cast_prod, Int.cast_prod]
  simp [sign_translation hP, prime_power_identity hP]

end AlgebraicLifting.OddTensor.GroupAlgebra
