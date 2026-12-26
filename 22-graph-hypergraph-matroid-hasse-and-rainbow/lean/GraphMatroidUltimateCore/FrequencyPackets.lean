import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
A weighted sum over pairs of permutations. Two different translation actions apply
according to whether or not the difference word is constant.
-/

namespace GraphMatroidUltimate

open Finset Equiv Function

theorem frequencyPackets {G X : Type*} [AddGroup G] [Fintype G]
    (S : Finset X) (T : G → X → X)
    (unit : ∀ x, T 0 x = x) (comp : ∀ a b x, T a (T b x) = T (a+b) x)
    (closed : ∀ x ∈ S, ∀ a, T a x ∈ S)
    (free : ∀ x ∈ S, Injective (fun a => T a x))
    (w : X → ℤ) (D : ℤ) (cost : ∀ x ∈ S, D ∣ ∑ a, w (T a x)) :
    D ∣ ∑ x ∈ S, w x := by
  classical
  let B := fun x => univ.image (fun a => T a x)
  have mem (x : X) : x ∈ B x := mem_image.mpr ⟨0, mem_univ _, unit x⟩
  have block (x : X) (a : G) : B (T a x) = B x := by
    ext y
    simp only [B, mem_image, mem_univ, true_and, comp]
    exact ⟨fun ⟨b, e⟩ => ⟨b+a, e⟩, fun ⟨b, e⟩ => ⟨b-a, by rw [sub_add_cancel, e]⟩⟩
  have part (x : X) (hx : x ∈ S) : (S.filter fun y => B y = B x) = B x := by
    ext y
    constructor
    · intro h
      rw [← (mem_filter.mp h).2]
      exact mem y
    · intro h
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨closed _ hx a, block _ _⟩
  rw [← sum_fiberwise_of_maps_to (s := S) (g := B) (t := S.image B)
    (fun _ h => mem_image_of_mem _ h) w]
  apply dvd_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  rw [part x hx]
  unfold B
  rw [sum_image (free x hx).injOn]
  exact cost x hx

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev FrequencyPair (p : ℕ) := Perm (ZMod p) × Perm (ZMod p)

def frequencyWord (x : FrequencyPair p) (i : K) : K := x.2 i - x.1 i - i

def frequencySum (n : K → ℤ) : ℤ :=
  ∑ x : FrequencyPair p, ∏ i, n (frequencyWord x i)

theorem frequencySum_pairs (n : K → ℤ) :
    frequencySum n = ∑ π : Perm K, ∑ σ : Perm K, ∏ i, n (σ i - π i - i) := by
  rw [frequencySum, Fintype.sum_prod_type]
  rfl

def frequencyRotate (g : K × K) (x : FrequencyPair p) : FrequencyPair p :=
  (Equiv.addRight g.2 * x.1 * Equiv.addRight g.1,
    Equiv.addRight (g.2 - g.1) * x.2 * Equiv.addRight g.1)

def frequencyTranslate (g : K × K) (x : FrequencyPair p) : FrequencyPair p :=
  (Equiv.addRight g.1 * x.1, Equiv.addRight (g.1 + g.2) * x.2)

theorem frequencyRotate_unit (x : FrequencyPair p) : frequencyRotate 0 x = x := by
  apply Prod.ext <;> apply Perm.ext <;> intro i
  · change x.1 (i+0)+0 = x.1 i
    simp
  · change x.2 (i+0)+(0-0) = x.2 i
    simp

theorem frequencyRotate_comp (a b : K × K) (x : FrequencyPair p) :
    frequencyRotate a (frequencyRotate b x) = frequencyRotate (a+b) x := by
  apply Prod.ext <;> apply Perm.ext <;> intro i
  · change x.1 (i+a.1+b.1)+b.2+a.2 = x.1 (i+(a.1+b.1))+(a.2+b.2)
    rw [add_assoc i]
    abel
  · change x.2 (i+a.1+b.1)+(b.2-b.1)+(a.2-a.1) =
      x.2 (i+(a.1+b.1))+((a.2+b.2)-(a.1+b.1))
    rw [add_assoc i]
    abel

theorem frequencyTranslate_unit (x : FrequencyPair p) : frequencyTranslate 0 x = x := by
  apply Prod.ext <;> apply Perm.ext <;> intro i
  · change x.1 i+0 = x.1 i
    simp
  · change x.2 i+(0+0) = x.2 i
    simp

theorem frequencyTranslate_comp (a b : K × K) (x : FrequencyPair p) :
    frequencyTranslate a (frequencyTranslate b x) = frequencyTranslate (a+b) x := by
  apply Prod.ext <;> apply Perm.ext <;> intro i
  · change x.1 i+b.1+a.1 = x.1 i+(a.1+b.1)
    abel
  · change x.2 i+(b.1+b.2)+(a.1+a.2) = x.2 i+((a.1+b.1)+(a.2+b.2))
    abel

theorem frequencyRotate_word (a : K × K) (x : FrequencyPair p) (i : K) :
    frequencyWord (frequencyRotate a x) i = frequencyWord x (i+a.1) := by
  change x.2 (i+a.1)+(a.2-a.1) - (x.1 (i+a.1)+a.2) - i =
    x.2 (i+a.1) - x.1 (i+a.1) - (i+a.1)
  abel

theorem frequencyTranslate_word (a : K × K) (x : FrequencyPair p) (i : K) :
    frequencyWord (frequencyTranslate a x) i = frequencyWord x i + a.2 := by
  change x.2 i+(a.1+a.2) - (x.1 i+a.1) - i = x.2 i - x.1 i - i + a.2
  abel

theorem frequencyTranslate_free (x : FrequencyPair p) :
    Injective (fun a => frequencyTranslate a x) := by
  intro a b h
  have e : x.1 0 + a.1 = x.1 0 + b.1 :=
    congrArg (fun y : FrequencyPair p => y.1 0) h
  have z := congrArg (fun y : FrequencyPair p => frequencyWord y 0) h
  simp only [frequencyTranslate_word] at z
  exact Prod.ext (add_left_cancel e) (add_left_cancel z)

theorem frequencyPeriod (z : K → K) (a : K) (ha : a ≠ 0) (h : ∀ i, z (i+a) = z i) :
    ∀ i, z i = z 0 := by
  have step : ∀ n : ℕ, z (n * a) = z 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  intro i
  have e := step (i / a).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha] at e
  exact e

def frequencyConstant (x : FrequencyPair p) : Prop :=
  ∀ i, frequencyWord x i = frequencyWord x 0

theorem frequencyRotate_free (x : FrequencyPair p) (hx : ¬ frequencyConstant x) :
    Injective (fun a => frequencyRotate a x) := by
  intro a b h
  have eq : a.1 = b.1 := by
    by_contra ne
    apply hx
    apply frequencyPeriod _ (a.1-b.1) (sub_ne_zero.mpr ne)
    intro i
    have z := congrArg (fun y : FrequencyPair p => frequencyWord y (i-b.1)) h
    simp only [frequencyRotate_word, sub_add_cancel] at z
    rwa [show i+(a.1-b.1) = i-b.1+a.1 by abel]
  have e : x.1 (0+a.1) + a.2 = x.1 (0+b.1) + b.2 :=
    congrArg (fun y : FrequencyPair p => y.1 0) h
  rw [eq] at e
  exact Prod.ext eq (add_left_cancel e)

end GraphMatroidUltimate
