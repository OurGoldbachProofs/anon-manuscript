import AlonTarsiAndRotaBasisSystems.AtrOrbit
import AlonTarsiAndRotaBasisSystems.AtrParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Shears

theorem sign_option {G : Type*} [Fintype G] [DecidableEq G] (f : Equiv.Perm G) :
    Equiv.Perm.sign f.optionCongr = Equiv.Perm.sign f := by
  symm
  refine Equiv.Perm.sign_bij (fun x _ => some x) (fun _ _ _ => rfl)
    (fun _ _ _ _ he => Option.some.inj he) ?_
  rintro (_|y) hy
  · exact False.elim (hy rfl)
  exact ⟨y, fun h => hy (congrArg some h), rfl⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Prolong the developed idempotent square by one distinguished point. -/
def prolong (f : Equiv.Perm G) : Option G → Equiv.Perm (Option G)
  | none => 1
  | some a => ((Equiv.addLeft a).permCongr f).optionCongr * Equiv.swap none (some a)

theorem diagonal (f : Equiv.Perm G) (x : G) : prolong f (some x) (some x) = none := by
  simp [prolong]

theorem margin (f : Equiv.Perm G) (hf : f 0 = 0) (x : G) :
    prolong f (some x) none = some x := by
  simp [prolong, hf]

theorem inside (f : Equiv.Perm G) {x y : G} (h : y ≠ x) :
    prolong f (some x) (some y) = some (x + f (y - x)) := by
  rw [prolong, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]
  change some (x + f (-x + y)) = _
  rw [sub_eq_add_neg, add_comm (-x)]

theorem developed (f : Equiv.Perm G) (a x y : G) :
    prolong f (some (a+x)) (some (a+y)) =
      Option.map (a + ·) (prolong f (some x) (some y)) := by
  by_cases h : y = x
  · subst y; simp [diagonal]
  rw [inside _ (show a + y ≠ a + x from fun he => h (add_left_cancel he)), inside _ h]
  simp [add_assoc]

theorem prolong_injective : Function.Injective (prolong (G := G)) := by
  intro f g h
  have he := congrFun h (some 0)
  rw [prolong, prolong] at he
  exact (Equiv.addLeft (0 : G)).permCongr.injective
    (Equiv.optionCongr_injective (mul_right_cancel he))

variable [Fintype G]

theorem prolong_latin (f : Equiv.Perm G) (hf : f 0 = 0)
    (hd : Function.Injective (fun x => f x - x)) : Latin (prolong f) := by
  rintro (_|y)
  · have he : (fun j => prolong f j none) = id := by
      funext j
      cases j with
      | none => rfl
      | some x => exact margin f hf x
    rw [he]
    exact Function.bijective_id
  let g := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hd)
  let c := ((Equiv.subLeft y).trans g).trans (Equiv.addLeft y)
  have ec : c y = y := by
    change y + (f (y-y) - (y-y)) = y
    simp [hf]
  let d : Equiv.Perm (Option G) := c.optionCongr * Equiv.swap none (some y)
  have he : (fun j => prolong f j (some y)) = d := by
    funext j
    cases j with
    | none => simp [prolong, d, ec]
    | some x =>
      by_cases h : y = x
      · subst x; simp [diagonal, d]
      rw [inside _ h]
      unfold d
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using Ne.symm h)]
      change some _ = some (y + (f (y-x) - (y-x)))
      congr 1
      abel
  rw [he]
  exact d.bijective

theorem prolong_sign (f : Equiv.Perm G) (ho : Odd (Fintype.card G)) :
    polarity (prolong f) = -Equiv.Perm.sign f := by
  unfold polarity
  rw [Fintype.prod_option]
  simp only [prolong, Equiv.Perm.sign_one, one_mul, map_mul, sign_option,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_swap (Option.not_mem_none _)]
  rw [Finset.prod_const, Finset.card_univ]
  obtain ⟨m, hm⟩ := ho
  rw [hm, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul, mul_neg, mul_one]

/-- Separate divisibility for both signs of actual Latin squares in the image. -/
theorem image_sectors {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hn : Odd (Fintype.card (Plane p A))) (u : ℤˣ) :
    let S := Set.range (fun f : Sector p A u => prolong f.val)
    p ∣ Nat.card S ∧ ∀ L ∈ S, Latin L ∧ polarity L = -u := by
  intro S
  have hi : Function.Injective (fun f : Sector p A u => prolong f.val) :=
    prolong_injective.comp Subtype.val_injective
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofInjective _ hi)]
    exact sector_divisible hp A u
  rintro _ ⟨f, rfl⟩
  exact ⟨prolong_latin _ f.property.1 f.property.2.1, by rw [prolong_sign _ hn, f.property.2.2]⟩

end Atr.Shears
