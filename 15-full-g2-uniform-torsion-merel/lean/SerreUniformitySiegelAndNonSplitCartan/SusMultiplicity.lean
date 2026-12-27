import SerreUniformitySiegelAndNonSplitCartan.SusParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem boundedFibres {I Y : Type} [Finite I] (X : SiegelModel)
    {L : Ground} {b D m : ℕ} (cap : PointCap X D b) (hl : HasLevelRoot L)
    (hd : degree L ≤ D) (f : I → X.point) (h : ∀ i, f i ∈ X.rational L)
    [DecidableEq Y] (u : I → Y) (hu : Function.Injective u) (s : I → Finset Y)
    (hm : ∀ i, (s i).card ≤ m) (collision : ∀ a c, f a = f c → u c ∈ s a) :
    Nat.card I ≤ m * b := by
  classical
  let : Fintype I := Fintype.ofFinite _
  have hi := cap L hl hd (Finset.univ.image f) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact h i)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine le_trans (Finset.card_le_mul_card_image (f := f) Finset.univ m ?_)
    (Nat.mul_le_mul_left _ hi)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine le_trans (Finset.card_le_card_of_injOn u ?_ hu.injOn) (hm i)
  intro j hj
  exact collision i j (Finset.mem_filter.mp hj).2.symm

theorem signedMultiplicity {X : SiegelModel} {L : Ground} {b D : ℕ} {p : Nat.Primes}
    (cap : PointCap X D b) (hl : HasLevelRoot L) (hd : degree L ≤ D)
    (f : Genuine p → X.point) (h : ∀ a, f a ∈ X.rational L)
    (col : ∀ a c, f a = f c → SignedEquivalent (parameter a) (parameter c)) :
    p.val ≤ 4 * b + 1 := by
  classical
  have ht : Nat.card (Genuine p) ≤ 4 * b :=
    boundedFibres X cap hl hd f h parameter (parameterInjective p)
      (fun i => {parameter i, -parameter i, (parameter i)⁻¹, -((parameter i)⁻¹)})
      (fun _ => Finset.card_le_four) (fun a c e => by
        simpa only [SignedEquivalent, Finset.mem_insert, Finset.mem_singleton] using col a c e)
  have := parameterLower p
  omega

theorem orientationMultiplicity {X : SiegelModel} {L : Ground} {b D n : ℕ}
    (cap : PointCap X D b) (hl : HasLevelRoot L) (hd : degree L ≤ D)
    (f : Fin n → X.point) (rev : Fin n → Fin n) (h : ∀ a, f a ∈ X.rational L)
    (col : ∀ a c, f a = f c → c = a ∨ c = rev a) : n ≤ 2 * b := by
  have ht : Nat.card (Fin n) ≤ 2 * b :=
    boundedFibres X cap hl hd f h id Function.injective_id
      (fun i => {i, rev i}) (fun _ => Finset.card_le_two)
      (fun a c e => by simpa using col a c e)
  simpa using ht

end SerreUniformitySiegelAndNonSplitCartan
