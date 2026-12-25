import GraphMatroidCore.HypergraphTensor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GraphMatroid
open Finset Function

variable {A V D : Type*} [AddCommGroup A] [Finite A] [Finite V]

/-- A word with pairwise distinct letters gives a free rotation orbit. -/
theorem wordFibres (w : (A ↪ V) → D)
    (cyc : ∀ (a : A) (f g : A ↪ V), (∀ i, g i = f (a + i)) → w g = w f) (d : D) :
    Nat.card A ∣ Nat.card {f // w f = d} := by
  let Y := {f // w f = d}
  let shift (a : A) (f : Y) : A ↪ V :=
    ⟨fun i => f.val (a + i), fun _ _ h => add_left_cancel (f.val.injective h)⟩
  let _ : AddAction A Y := {
    vadd := fun a f => ⟨shift a f, (cyc a f.val _ (fun _ => rfl)).trans f.property⟩
    zero_vadd := fun f => Subtype.ext (Embedding.ext fun i => congrArg f.val (zero_add i))
    add_vadd := fun a b f => Subtype.ext (Embedding.ext fun i =>
      congrArg f.val (by rw [add_comm a b, add_assoc])) }
  apply freeDivides A Y
  intro f a h
  have he : f.val (a + 0) = f.val 0 := congrArg (fun z : Y => z.val 0) h
  simpa using f.val.injective he

omit [Finite A] [Finite V] in
theorem injectiveDiagonal [Fintype A] [Fintype V] {R : Type*} [CommRing R]
    (hA : (Fintype.card A : R) = 0) (w : (A ↪ V) → R)
    (cyc : ∀ (a : A) (f g : A ↪ V), (∀ i, g i = f (a + i)) → w g = w f)
    (x : V → R) : ∑ f : A ↪ V, w f * ∏ i, x (f i) = 0 := by
  classical
  let z := fun f : A ↪ V => w f * ∏ i, x (f i)
  have hz : ∀ (a : A) (f g : A ↪ V), (∀ i, g i = f (a + i)) → z g = z f := by
    intro a f g h
    unfold z
    simp only [cyc a f g h, h]
    exact congrArg (w f * ·) (Equiv.prod_comp (Equiv.addLeft a) (fun i => x (f i)))
  change ∑ f, z f = 0
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image z) (g := z)
    (fun i hi => mem_image_of_mem z hi) z]
  apply sum_eq_zero
  intro d _
  have hc := wordFibres z hz d
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  obtain ⟨k, hk⟩ := hc
  calc
    _ = ∑ _f ∈ univ.filter (fun f => z f = d), d :=
      sum_congr rfl fun _ h => (mem_filter.mp h).2
    _ = 0 := by rw [sum_const, hk, nsmul_eq_mul, Nat.cast_mul, hA, zero_mul, zero_mul]

omit [Finite A] [Finite V] in
theorem switchedTensor [Fintype A] [Fintype V] {R : Type*} [CommRing R]
    (hA : (Fintype.card A : R) = 0) (w : (A ↪ V) → R)
    (cyc : ∀ (a : A) (f g : A ↪ V), (∀ i, g i = f (a + i)) → w g = w f)
    (x t : V → R) :
    (∑ v, t v * x v ^ Fintype.card A) + (∑ f : A ↪ V, w f * ∏ i, x (f i)) =
    ∑ v, t v * x v ^ Fintype.card A := by
  rw [injectiveDiagonal hA w cyc, add_zero]

end GraphMatroid
