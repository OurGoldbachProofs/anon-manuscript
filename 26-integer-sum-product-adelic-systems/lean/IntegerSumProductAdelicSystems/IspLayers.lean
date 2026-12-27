import IntegerSumProductAdelicSystems.IspDilation
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def level (p x : ℕ) := x.factorization p

def mantissa (p x : ℕ) := x / p ^ level p x

def layer (p : ℕ) (A : Finset ℕ) (i : ℕ) := A.filter fun x => level p x = i

def Strips (p H : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, 0 < x ∧ mantissa p x ≤ H

theorem level_mul (p : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    level p (x*y) = level p x + level p y := by
  simp only [level, Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply]

theorem reassemble (p x : ℕ) : p ^ level p x * mantissa p x = x :=
  Nat.ordProj_mul_ordCompl_eq_self x p

theorem same_layer_injective {p x y : ℕ} (he : level p x = level p y)
    (hu : mantissa p x = mantissa p y) : x = y :=
  calc
    _ = p ^ level p x * mantissa p x := (reassemble p x).symm
    _ = p ^ level p y * mantissa p y := by rw [he,hu]
    _ = _ := reassemble p y

theorem layer_product (p H : ℕ) (A : Finset ℕ) (hs : Strips p H A) (i : ℕ) :
    (layer p A i).card * A.card ≤ dmax (H * H) * (pairs A A (· * ·)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun z : ℕ × ℕ => z.1 * z.2)
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact mem_pairs.mpr ⟨_, (Finset.mem_filter.mp hx).1, _, hy, rfl⟩
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_pairs.mp ht
  have hpos := Nat.mul_pos (hs x hx).1 (hs y hy).1
  have hbound : mantissa p (x * y) ≤ H * H := by
    rw [show mantissa p (x * y) = mantissa p x * mantissa p y from Nat.ordCompl_mul x y p]
    exact Nat.mul_le_mul (hs x hx).2 (hs y hy).2
  apply le_trans _ (divisor_le_dmax hbound)
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => mantissa p z.1)
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2
    refine Nat.mem_divisors.mpr ⟨⟨mantissa p z.2, ?_⟩, (Nat.ordCompl_pos p hpos.ne').ne'⟩
    rw [← h]
    exact Nat.ordCompl_mul z.1 z.2 p
  · intro z hz w hw he
    obtain ⟨hz',ez⟩ := Finset.mem_filter.mp hz
    obtain ⟨hw',ew⟩ := Finset.mem_filter.mp hw
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hz').1
    have hw₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hw').1).2
    have he₁ := same_layer_injective (hz₂.trans hw₂.symm) he
    exact Prod.ext he₁ (Nat.eq_of_mul_eq_mul_left (hs z.1 hz₁).1 (by rw [ez,he₁,ew]))

theorem low_digits {p x y t : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hy : 0 < y) (ht : 0 < t) (h : level p x + t ≤ level p y) :
    level p (x+y) = level p x ∧ mantissa p (x+y) ≡ mantissa p x [MOD p ^ t] := by
  have hd : p ^ (level p x + t) ∣ y :=
    (hp.pow_dvd_iff_le_factorization hy.ne').mpr h
  rw [pow_add] at hd
  obtain ⟨z,hz⟩ := hd
  let u := mantissa p x + p ^ t * z
  have he : x+y = p ^ level p x * u := by
    unfold u
    rw [Nat.mul_add, reassemble, ← Nat.mul_assoc, ← hz]
  have hu : ¬p ∣ u := by
    have hd' : p ∣ p ^ t * z := dvd_mul_of_dvd_left (dvd_pow_self _ ht.ne') _
    exact fun hpu => Nat.not_dvd_ordCompl hp hx.ne' ((Nat.dvd_add_iff_left hd').mpr hpu)
  have hu₀ : u ≠ 0 := fun e => hu (by rw [e]; exact dvd_zero _)
  have hu₁ : level p u = 0 := by
    exact Nat.eq_zero_of_not_pos fun hpos => hu ((hp.dvd_iff_one_le_factorization hu₀).mpr hpos)
  have hlev : level p (x+y) = level p x := by
    rw [he, level_mul p (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hu₀), hu₁, Nat.add_zero]
    exact Nat.factorization_pow_self hp
  refine ⟨hlev, ?_⟩
  have hm : mantissa p (x+y) = u := by
    unfold mantissa
    rw [hlev, he, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  rw [hm]
  simp [u, Nat.ModEq, Nat.add_mod]

def farPairs (p t : ℕ) (A : Finset ℕ) :=
  (A ×ˢ A).filter fun z => level p z.1 + t ≤ level p z.2

theorem separated_sums {p H t : ℕ} (hp : p.Prime) (ht : 0 < t) (hH : H < p ^ t)
    (A : Finset ℕ) (hs : Strips p H A) :
    (farPairs p t A).card ≤ (pairs A A (· + ·)).card := by
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 + z.2)
  · intro z hz
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hz).1
  intro z hz w hw he
  obtain ⟨hz',ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw',ew⟩ := Finset.mem_filter.mp hw
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz'
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hw'
  obtain ⟨lz,dz⟩ := low_digits hp (hs _ hx).1 (hs _ hy).1 ht ez
  obtain ⟨lw,dw⟩ := low_digits hp (hs _ hu).1 (hs _ hv).1 ht ew
  change z.1 + z.2 = w.1 + w.2 at he
  rw [he] at lz dz
  have eq := same_layer_injective (lz.symm.trans lw) ((dz.symm.trans dw).eq_of_lt_of_lt
    (lt_of_le_of_lt (hs _ hx).2 hH) (lt_of_le_of_lt (hs _ hu).2 hH))
  rw [eq] at he
  exact Prod.ext eq (Nat.add_left_cancel he)

def nearPairs (p t : ℕ) (A : Finset ℕ) :=
  (A ×ˢ A).filter fun z => level p z.1 < level p z.2 + t ∧ level p z.2 < level p z.1 + t

theorem near_cost {p t m : ℕ} (A : Finset ℕ) (hm : ∀ i, (layer p A i).card ≤ m) :
    (nearPairs p t A).card ≤ m * (A.card * (2 * t - 1)) := by
  let f := fun z : ℕ × ℕ => (z.1, level p z.2 + t - level p z.1 - 1)
  rw [← Finset.card_range (2 * t - 1), ← Finset.card_product]
  apply Finset.card_le_mul_card_image_of_maps_to (f := f)
  · intro z hz
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1, Finset.mem_range.mpr (by
      dsimp [f]; omega)⟩
  intro w _
  apply le_trans _ (hm (level p w.1 + w.2 + 1 - t))
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
    obtain ⟨h,h₁,_⟩ := Finset.mem_filter.mp hz'
    refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h).2, ?_⟩
    rw [← he]
    dsimp [f]
    omega
  · intro x hx y hy he
    have H : f x = f y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have Hx : (f x).1 = (f y).1 := congrArg Prod.fst H
    exact Prod.ext Hx he

theorem partition_pairs (p t : ℕ) (A : Finset ℕ) :
    A.card ^ 2 ≤ 2 * (farPairs p t A).card + (nearPairs p t A).card := by
  let F := farPairs p t A
  have sub : A ×ˢ A ⊆ (F ∪ F.image Prod.swap) ∪ nearPairs p t A := by
    intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    by_cases h₁ : level p z.1 + t ≤ level p z.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h₁⟩))
    by_cases h₂ : level p z.2 + t ≤ level p z.1
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hy,hx⟩, h₂⟩, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, lt_of_not_ge h₂, lt_of_not_ge h₁⟩)
  rw [sq, ← Finset.card_product, two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _)) _))

theorem strip_tradeoff {p H t : ℕ} (hp : p.Prime) (ht : 0 < t) (hH : H < p ^ t)
    (A : Finset ℕ) (hs : Strips p H A) :
    A.card ^ 2 ≤ 2 * (pairs A A (· + ·)).card +
      (2*t-1) * dmax (H*H) * (pairs A A (· * ·)).card := by
  by_cases ha : A.Nonempty
  · let f := fun i => (layer p A i).card
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup (A.image (level p)) (ha.image _) f
    have hm : ∀ j, (layer p A j).card ≤ f i := by
      intro j
      by_cases hj : (layer p A j).Nonempty
      · obtain ⟨x,hx⟩ := hj
        rw [← he]
        exact Finset.le_sup (f := f) (Finset.mem_image.mpr
          ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hj, Finset.card_empty]
        exact Nat.zero_le _
    refine (partition_pairs p t A).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (separated_sums hp ht hH A hs)) ((near_cost A hm).trans ?_))
    rw [← Nat.mul_assoc, Nat.mul_comm (f i * A.card), Nat.mul_assoc (2*t-1)]
    exact Nat.mul_le_mul_left _ (layer_product p H A hs i)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

end IntegerSumProductAdelicSystems
