import AlonTarsiAndRotaBasisSystems.AtrProlong

/-!
# Simultaneous row and column signs on the developed squares

Passing from a commuting orthomorphism to its right translate changes
the associated difference permutation by translations on individual
fibers. These preserve sign, even when the translations differ from one
fiber to the next.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Shears

noncomputable section

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {u : ℤˣ}

def difference (z : Sector p A u) : Equiv.Perm (Plane p A) :=
  Equiv.ofBijective (diff z.val) (Finite.injective_iff_bijective.mp z.property.2.1)

theorem twist_sign (z : Sector p A u) :
    Equiv.Perm.sign (difference (twist z)) = Equiv.Perm.sign (difference z) := by
  let S := shear p A
  have he : difference (twist z) = S * difference z * S⁻¹ := by
    refine Equiv.ext fun x => ?_
    change S (z.val (S⁻¹ x)) - x = S (z.val (S⁻¹ x) - S⁻¹ x)
    rw [shear_sub, show shear p A (S⁻¹ x) = x from S.apply_symm_apply _]
  rw [he, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem fiber_period (g : Equiv.Perm (Plane p A)) (ht : ∀ x, (g x).2 = x.2)
    (hc : ∀ x y : Plane p A, x.2 = y.2 → (g x).1 - x.1 = (g y).1 - y.1) :
    g ^ p = 1 := by
  have he (n : ℕ) (x : Plane p A) :
      (g ^ n) x = (x.1 + n * ((g x).1 - x.1),x.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : ((g ^ n) x).2 = x.2 := by rw [ih]
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine Prod.ext ?_ ((ht _).trans h)
      have hh := hc _ _ h
      rw [sub_eq_iff_eq_add.mp hh, ih]
      simp only [Nat.cast_succ, add_mul, one_mul]
      abel
  apply Equiv.ext
  intro x
  rw [he]
  simp

theorem roll_sign (hp : Odd p) (z : Fixed p A u) :
    Equiv.Perm.sign (difference (roll hp z).val) = Equiv.Perm.sign (difference z.val) := by
  let d := difference z.val
  let e := difference (roll hp z).val
  let g := e * d⁻¹
  have hd : Function.Commute d (shear p A) := by
    intro x
    change z.val.val (shear p A x) - shear p A x = shear p A (z.val.val x - x)
    rw [commute_fixed z x, shear_sub]
  have he (x : Plane p A) : g (d x) = ((d x).1 + (z.val.val x).2.1,(d x).2) := by
    rw [show g (d x) = e x by simp [g]]
    change z.val.val (shear p A x) - x =
      ((z.val.val x - x).1 + (z.val.val x).2.1,(z.val.val x - x).2)
    rw [commute_fixed z x]
    refine Prod.ext ?_ rfl
    change (z.val.val x).1 + (z.val.val x).2.1 - x.1 = (z.val.val x).1 - x.1 + _
    abel
  have hg : g ^ p = 1 := by
    apply fiber_period
    · intro x
      obtain ⟨t,rfl⟩ := d.surjective x
      rw [he]
    · intro x y h
      obtain ⟨a,rfl⟩ := d.surjective x
      obtain ⟨b,rfl⟩ := d.surjective y
      have hab := orbit_tail d.injective hd h
      have hdiff : (z.val.val a).2.1 - a.2.1 = (z.val.val b).2.1 - b.2.1 :=
        congrArg Prod.fst h
      rw [hab] at hdiff
      rw [he,he]
      simp only [add_sub_cancel_left, sub_left_inj.mp hdiff]
  have hg1 := congrArg Equiv.Perm.sign hg
  rw [map_pow, map_one] at hg1
  have hs : Equiv.Perm.sign g = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h
    · exact h
    rw [h, hp.neg_one_pow] at hg1
    contradiction
  change Equiv.Perm.sign e = Equiv.Perm.sign d
  rw [show e = g * d by simp [g], map_mul, hs, one_mul]

/-- Any condition invariant under both stages inherits the divisibility. -/
theorem refined (hp : Odd p) (P : Sector p A u → Prop)
    (ht : ∀ z, P z → P (twist z)) (hr : ∀ z : Fixed p A u, P z.val → P (roll hp z).val) :
    p ∣ Nat.card {z // P z} := by
  classical
  let X := {z // P z}
  let t : X → X := fun z => ⟨twist z.val, ht _ z.property⟩
  let Y := Function.fixedPoints t
  let castF : Y → Fixed p A u := fun z =>
    ⟨z.val.val, congrArg Subtype.val (show t z.val = z.val from z.property)⟩
  let r : Y → Y := fun z =>
    ⟨⟨(roll hp (castF z)).val,hr _ z.val.property⟩,Subtype.ext (roll hp (castF z)).property⟩
  have inj : Function.Injective castF := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : Fixed p A u => w.val) h))
  have tper : t^[p] = id := by
    have h : Function.Semiconj (fun z : X => z.val) t twist := fun _ => rfl
    funext z
    apply Subtype.ext
    exact (h.iterate_right p z).trans (congrFun twist_cycle z.val)
  have rper : r^[p] = id := by
    have h : Function.Semiconj castF r (roll hp) := fun _ => rfl
    funext z
    apply inj
    exact (h.iterate_right p z).trans (congrFun (roll_cycle hp) (castF z))
  let : Fintype X := Fintype.ofFinite _
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) (f := t)
    (by rw [pow_one]; exact tper)
  have h2 := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) (f := r)
    (by rw [pow_one]; exact rper)
  have he : IsEmpty (Function.fixedPoints r) :=
    ⟨fun z => roll_free hp (castF z.val) (congrArg castF (show r z.val = z.val from z.property))⟩
  simp only [← Nat.card_eq_fintype_card] at h1 h2
  apply (h1.dvd_iff (dvd_refl p)).mpr
  apply (h2.dvd_iff (dvd_refl p)).mpr
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr he]
  exact dvd_zero _

def opposite (z : Sector p A u) : Equiv.Perm (Plane p A) :=
  difference z * Equiv.neg _

theorem column_identity (z : Sector p A u) (x y : Option (Plane p A)) :
    prolong z.val x y = prolong (opposite z) y x := by
  have h0 : opposite z 0 = 0 := by
    change z.val (-(0 : Plane p A)) - -0 = 0
    rw [neg_zero, z.property.1, sub_zero]
  cases x <;> cases y
  · rfl
  · exact (margin _ h0 _).symm
  · exact margin _ z.property.1 _
  rename_i x y
  by_cases h : x = y
  · subst y; rw [diagonal,diagonal]
  rw [inside _ (Ne.symm h), inside _ h]
  change some (x + z.val (y-x)) = some (y + (z.val (-(x-y)) - -(x-y)))
  rw [neg_sub]
  congr 1
  abel

theorem developed_weight (z : Sector p A u) (hn : Odd (Fintype.card (Plane p A))) :
    weight (prolong z.val) =
      ((u * Equiv.Perm.sign (difference z) * Equiv.Perm.sign (Equiv.neg (Plane p A)) : ℤˣ) : ℤ) := by
  have he (i : Option (Plane p A)) :
      eps (fun j => prolong z.val j i) = (Equiv.Perm.sign (prolong (opposite z) i) : ℤ) := by
    rw [show (fun j => prolong z.val j i) = prolong (opposite z) i from
      funext (fun j => column_identity z j i), eps_perm]
  rw [weight, ← polarity_val]
  simp_rw [he]
  rw [← polarity_val, prolong_sign _ hn, prolong_sign _ hn, ← Units.val_mul,
    neg_mul_neg, z.property.2.2, opposite, map_mul, mul_assoc]

/-- Refine simultaneously by both signs, hence also by the row-column weight. -/
theorem joint_sectors (hp : Odd p) (W : Type*) [AddCommGroup W] [Fintype W] [DecidableEq W]
    (hn : Odd (Fintype.card (Plane p W))) (a b : ℤˣ) :
    let X := {z : Sector p W a // Equiv.Perm.sign (difference z) = b}
    let L := Set.range (fun z : X => prolong z.val.val)
    p ∣ Nat.card L ∧ ∀ s ∈ L, Latin s ∧ polarity s = -a ∧
      weight s = ((a * b * Equiv.Perm.sign (Equiv.neg (Plane p W)) : ℤˣ) : ℤ) := by
  intro X L
  have h : Function.Injective (fun z : X => prolong z.val.val) :=
    prolong_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofInjective _ h)]
    exact refined hp (fun z : Sector p W a => Equiv.Perm.sign (difference z) = b)
      (fun z hz => (twist_sign z).trans hz) (fun z hz => (roll_sign hp z).trans hz)
  rintro _ ⟨z,rfl⟩
  exact ⟨prolong_latin _ z.val.property.1 z.val.property.2.1,
    by rw [prolong_sign _ hn, z.val.property.2.2],
    by rw [developed_weight z.val hn, z.property]⟩

end

end Atr.Shears
