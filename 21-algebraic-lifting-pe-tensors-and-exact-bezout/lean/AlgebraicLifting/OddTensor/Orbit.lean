import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor

open Finset Function Fin.CommRing
variable {A R : Type} [Fintype A] [CommRing R] {d p : ℕ}

def evalDiag (T : (Fin d → A) → R) (x : A → R) :=
  ∑ a, T a * ∏ j, x (a j)

def Pure (a : Fin d → A) : Prop := ∃ i, a = fun _ => i

open scoped Classical in
def mixedClass {B : Type} (q : (Fin d → A) → B) (v : B) :=
  univ.filter (fun a => ¬ Pure a ∧ q a = v)

theorem orbitDiag [NeZero d] [CharP R p] {B : Type}
    (T : (Fin d → A) → R) (x : A → R) (q : (Fin d → A) → B)
    (weight : ∀ a b, q a = q b → T a * ∏ j, x (a j) = T b * ∏ j, x (b j))
    (size : ∀ a, ¬ Pure a → T a ≠ 0 → p ∣ (mixedClass q (q a)).card) :
    evalDiag T x = ∑ i, T (fun _ => i) * x i ^ d := by
  classical
  let f := fun a => T a * ∏ j, x (a j)
  have hzero : ∑ a with ¬ Pure a, f a = 0 := by
    let s := univ.filter (fun a : Fin d → A => ¬ Pure a)
    change ∑ a ∈ s, f a = 0
    rw [← sum_fiberwise_of_maps_to (g := q) (t := s.image q)
      (fun i hi => mem_image_of_mem q hi)]
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    have hs : s.filter (fun b => q b = q a) = mixedClass q (q a) := by
      simp [s, mixedClass, filter_filter]
    rw [hs, sum_congr rfl (g := fun _ => f a) (fun b hb =>
      weight b a (mem_filter.mp hb).2.2), sum_const, nsmul_eq_mul]
    by_cases h : T a = 0
    · simp [f, h]
    rw [(CharP.cast_eq_zero_iff R p _).mpr (size a (mem_filter.mp ha).2 h), zero_mul]
  have hi : univ.filter (Pure (d := d) (A := A)) =
      univ.image (fun i : A => fun _ : Fin d => i) := by
    ext a
    simp [Pure, eq_comm]
  change ∑ a, f a = _
  rw [← sum_filter_add_sum_filter_not univ Pure f, hzero, add_zero, hi,
    sum_image (fun _ _ _ _ h => congrFun h 0)]
  simp [f]

variable [NeZero d]

def shift (a : Fin d → A) (j : Fin d) := a (j + 1)

theorem shift_iterate {A : Type} (a : Fin d → A) (k : ℕ) (j : Fin d) :
    (shift^[k] a) j = a (j + (k : Fin d)) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    simp [shift, ih, add_assoc, add_comm (1 : Fin d)]

theorem mixed_divisible [Fact p.Prime] {e : ℕ} (hd : d = p ^ e)
    {B : Type} (q : (Fin d → A) → B) (hq : ∀ a, q (shift a) = q a) (v : B) :
    p ∣ (mixedClass q v).card := by
  classical
  let s := mixedClass q v
  have hs (a : ↥s) : shift a.val ∈ s := by
    obtain ⟨hm, hv⟩ := (mem_filter.mp a.property).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, (hq _).trans hv⟩
    rintro ⟨i, hi⟩
    apply hm
    refine ⟨i, funext fun j => ?_⟩
    simpa [shift] using congrFun hi (j - 1)
  let g : ↥s → ↥s := fun a => ⟨_, hs a⟩
  have hg (a : ↥s) (k : ℕ) : (g^[k] a).val = shift^[k] a.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
  have per : g^[p ^ e] = id := by
    funext a
    apply Subtype.ext
    rw [hg, ← hd]
    funext j
    rw [shift_iterate, Fin.natCast_eq_zero.mpr (dvd_refl d), add_zero]
    rfl
  have empty : IsEmpty (fixedPoints g) := by
    refine ⟨fun a => ?_⟩
    apply (mem_filter.mp a.val.property).2.1
    refine ⟨a.val.val 0, funext fun j => ?_⟩
    have h := congrFun (hg a.val j.val) 0
    rw [shift_iterate, zero_add, Fin.cast_val_eq_self, IsFixedPt.iterate a.property] at h
    exact h.symm
  have h := Equiv.Perm.card_fixedPoints_modEq per
  rw [Fintype.card_eq_zero_iff.mpr empty, Fintype.card_coe] at h
  exact Nat.modEq_zero_iff_dvd.mp h

theorem cyclicPowerDiag [CharP R p] [Fact p.Prime] {e : ℕ} (hd : d = p ^ e)
    (T : (Fin d → A) → R) (h : ∀ a, T (shift a) = T a) (x : A → R) :
    evalDiag T x = ∑ i, T (fun _ => i) * x i ^ d := by
  let q := fun a => T a * ∏ j, x (a j)
  have hq (a) : q (shift a) = q a := by
    dsimp only [q]
    rw [h, show (∏ j, x (shift a j)) = ∏ j, x (a j) from
      Equiv.prod_comp (Equiv.addRight (1 : Fin d)) (fun j => x (a j))]
  exact orbitDiag (p := p) T x q (fun _ _ h' => h')
    (fun _ _ _ => mixed_divisible hd q hq _)

theorem cyclicDiag [Fact p.Prime] [CharP R p]
    (T : (Fin p → A) → R) (h : ∀ a, T (shift a) = T a) (x : A → R) :
    evalDiag T x = ∑ i, T (fun _ => i) * x i ^ p :=
  cyclicPowerDiag (p := p) (pow_one p).symm T h x

/-- The permutation class of a word has size the corresponding multinomial. -/
def wordClass (a : Fin d → A) := Set.range fun u : Equiv.Perm (Fin d) => a ∘ u

theorem class_perm {A : Type} {d : ℕ} (a : Fin d → A) (u : Equiv.Perm (Fin d)) :
    wordClass (a ∘ u) = wordClass a := by
  ext b
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.trans u, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.trans u.symm, by ext j; simp⟩

theorem multinomial_dvd [Fact p.Prime] {e : ℕ} (hd : d = p ^ e) (a : Fin d → A) :
    p ∣ (mixedClass wordClass (wordClass a)).card :=
  mixed_divisible hd wordClass (fun b => class_perm b (Equiv.addRight 1)) _

theorem symmetricSupportDiag [CharP R p]
    (T : (Fin d → A) → R) (h : ∀ a (u : Equiv.Perm (Fin d)), T (a ∘ u) = T a)
    (hs : ∀ a, ¬ Pure a → T a ≠ 0 → p ∣ (mixedClass wordClass (wordClass a)).card)
    (x : A → R) : evalDiag T x = ∑ i, T (fun _ => i) * x i ^ d := by
  refine orbitDiag T x wordClass ?_ hs
  intro a b hab
  have ha : a ∈ wordClass b := hab ▸ (show a ∈ wordClass a from ⟨Equiv.refl _, rfl⟩)
  obtain ⟨u, rfl⟩ := ha
  change T (b ∘ u) * (∏ j, x ((b ∘ u) j)) = _
  rw [h, show (∏ j, x ((b ∘ u) j)) = ∏ j, x (b j) from Equiv.prod_comp u (fun j => x (b j))]

theorem symmetricDiag [Fact p.Prime] [CharP R p] {e : ℕ} (hd : d = p ^ e)
    (T : (Fin d → A) → R) (h : ∀ a (u : Equiv.Perm (Fin d)), T (a ∘ u) = T a)
    (x : A → R) : evalDiag T x = ∑ i, T (fun _ => i) * x i ^ d :=
  symmetricSupportDiag T h (fun a _ _ => multinomial_dvd hd a) x

end AlgebraicLifting.OddTensor
