module
public import Mathlib.Algebra.Field.ZMod
public import BooleanFourierAndSunflowers.GrowthPopular

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

variable {α β : Type*} [DecidableEq β]

def collisions (S : Finset α) (f : α → β) :=
  ∑ x ∈ S, #{y ∈ S | f y = f x}

theorem collision_bound {S : Finset α} {T : Finset β} {f : α → β}
    (hm : ∀ x ∈ S, f x ∈ T) :
    #S ^ 2 ≤ #T * collisions S f := by
  let m := fun b => #{x ∈ S | f x = b}
  have he : collisions S f = ∑ b ∈ T, m b ^ 2 := by
    unfold collisions
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun b _ => ?_
    change (∑ x ∈ S with f x = b, m (f x)) = _
    rw [sum_const_nat (m := m b) (fun x hx => congrArg m (mem_filter.mp hx).2), sq]
  have hs : #S = ∑ b ∈ T, m b := card_eq_sum_card_fiberwise hm
  rw [he, hs]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) T 1 m

variable {p : ℕ} [Fact p.Prime]

def project (r : ZMod p) (x : ZMod p × ZMod p) := x.1 + r * x.2

theorem same_slope {x y : ZMod p × ZMod p} (hn : x ≠ y) {r s : ZMod p}
    (hr : project r y = project r x) (hs : project s y = project s x) : r = s := by
  unfold project at *
  have hd : x.2 ≠ y.2 := by
    intro he
    rw [he] at hr
    exact hn (Prod.ext (add_right_cancel hr).symm he)
  have he : (r - s) * (x.2 - y.2) = 0 := by
    rw [sub_mul, mul_sub, mul_sub]
    have ht : r * x.2 - r * y.2 = y.1 - x.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ x.1, add_comm y.1]
      exact hr.symm.trans (add_comm _ _)
    have hu : s * x.2 - s * y.2 = y.1 - x.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ x.1]
      exact hs.symm
    rw [ht, hu, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hd))

theorem projection_average (S : Finset (ZMod p × ZMod p)) (hp : #S ≤ p) :
    ∑ r : ZMod p, collisions S (project r) ≤ ∑ _ : ZMod p, 2 * #S := by
  have hpair : ∀ x y : ZMod p × ZMod p,
      #{r : ZMod p | project r y = project r x} ≤ (if y = x then p else 0) + 1 := by
    intro x y
    by_cases h : y = x
    · simp only [h, ite_true]
      exact (card_filter_le ..).trans (by rw [card_univ, ZMod.card]; omega)
    · rw [ite_eq_right h, zero_add]
      exact card_le_one_iff.mpr fun ha hb => same_slope (Ne.symm h) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  unfold collisions
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S, (p + #S) := by
      refine sum_le_sum fun x hx => ?_
      simp_rw [card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ S, ((if y = x then p else 0) + 1) := by
          exact sum_le_sum fun y _ => by rw [← card_filter]; exact hpair x y
        _ = _ := by rw [sum_add_distrib]; simp [hx]
    _ ≤ ∑ _ ∈ S, 2 * p := sum_le_sum fun x _ => by omega
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, ZMod.card]; ring

theorem projection_large (S : Finset (ZMod p × ZMod p)) (hp : #S ≤ p) :
    ∃ r : ZMod p, #S ≤ 2 * #(S.image (project r)) := by
  obtain ⟨r, _, hr⟩ := exists_le_of_sum_le univ_nonempty (projection_average S hp)
  refine ⟨r, ?_⟩
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  apply Nat.le_of_mul_le_mul_right _ h.card_pos
  rw [← sq, mul_assoc, Nat.mul_left_comm]
  exact (collision_bound (S := S) (T := S.image (project r)) (f := project r)
    (fun _ hx => mem_image_of_mem _ hx)).trans (Nat.mul_le_mul_left _ hr)

/-- Step by one from the last small projection. Its collision gives the four coefficients. -/
theorem pivot {B : Finset (ZMod p)} (hb : 2 < #B) (hp : #B ^ 2 ≤ p) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, ∃ r : ZMod p,
      c ≠ d ∧ r * (c - d) = a - b ∧ #B ^ 2 ≤ 2 * #((B ×ˢ B).image (project (r + 1))) := by
  let S := B ×ˢ B
  have hs : #S = #B ^ 2 := by rw [show S = B ×ˢ B from rfl, card_product, sq]
  let large := fun n : ℕ => #S ≤ 2 * #(S.image (project (n : ZMod p)))
  have hex : ∃ n, large n := by
    obtain ⟨r, hr⟩ := projection_large S (hs.le.trans hp)
    exact ⟨r.val, by unfold large; rw [ZMod.natCast_zmod_val]; exact hr⟩
  have hz : ¬ large 0 := by
    have ht : S.image (project (0 : ZMod p)) ⊆ B := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      simpa [project] using (mem_product.mp hx).1
    unfold large
    rw [Nat.cast_zero, hs, sq]
    exact not_le.mpr ((Nat.mul_le_mul_left 2 (card_le_card ht)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hb (by omega)))
  have hstep : ∃ n, ¬large n ∧ large (n + 1) := by
    obtain ⟨n, hn⟩ := hex
    induction n with
    | zero => exact (hz hn).elim
    | succ n ih =>
      by_cases he : large n
      · exact ih he
      · exact ⟨n, he, hn⟩
  obtain ⟨n, hn, hn'⟩ := hstep
  let r : ZMod p := n
  have hni : ¬ Set.InjOn (project r) ↑S := fun h => hn (by
    change #S ≤ 2 * #(S.image (project r)); rw [card_image_iff.mpr h]; omega)
  unfold Set.InjOn at hni
  push Not at hni
  obtain ⟨x, hx, y, hy, he, hne⟩ := hni
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.mp hy
  refine ⟨y.1, hy₁, x.1, hx₁, x.2, hx₂, y.2, hy₂, r, ?_, ?_, ?_⟩
  · intro h
    unfold project at he
    rw [h] at he
    exact hne (Prod.ext (add_right_cancel he) h)
  · rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm _ x.1]
    exact he
  · unfold large at hn'
    rw [Nat.cast_add, Nat.cast_one, hs] at hn'
    exact hn'

def dilate (A : Finset (ZMod p)) (a : ZMod p) := A.image (a * ·)

theorem dilate_card (A : Finset (ZMod p)) {a : ZMod p} (ha : a ≠ 0) :
    #(dilate A a) = #A :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ ha h)

theorem overlap_count (A : Finset (ZMod p)) (hz : 0 ∉ A) :
    collisions (A ×ˢ A) (fun x => x.1 * x.2) =
      ∑ a ∈ A, ∑ b ∈ A, #(dilate A a ∩ dilate A b) := by
  rw [collisions, sum_product]
  refine sum_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => hz (h ▸ ha)
  simp_rw [card_filter, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hb0 : b ≠ 0 := fun h => hz (h ▸ hb)
  rw [← sum_product' A A (fun u v => if b * v = a * u then 1 else 0), ← card_filter]
  refine card_bij (fun x _ => a * x.1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    exact mem_inter.mpr ⟨mem_image_of_mem _ h₁, mem_image.mpr ⟨x.2, h₂, he⟩⟩
  · intro x hx y hy he
    exact Prod.ext (mul_left_cancel₀ ha0 he)
      (mul_left_cancel₀ hb0 ((mem_filter.mp hx).2.trans (he.trans (mem_filter.mp hy).2.symm)))
  · intro s hs
    obtain ⟨ha, hb⟩ := mem_inter.mp hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, he⟩ := mem_image.mp hb
    exact ⟨(u,v), mem_filter.mpr ⟨mk_mem_product hu hv, he⟩, rfl⟩

theorem rich_dilates {A : Finset (ZMod p)} (hn : A.Nonempty) (hz : 0 ∉ A)
    {K : ℕ} (hk : #(A * A) ≤ K * #A) :
    ∃ a ∈ A, ∃ B ⊆ A, #A ≤ 2 * K * #B ∧
      ∀ b ∈ B, #A ≤ 2 * K * #(dilate A a ∩ dilate A b) := by
  let m := fun a b => #(dilate A a ∩ dilate A b)
  have he := collision_bound (S := A ×ˢ A) (T := A * A) (f := fun x => x.1 * x.2)
    (fun _ hx => mul_mem_mul (mem_product.mp hx).1 (mem_product.mp hx).2)
  rw [card_product, overlap_count A hz] at he
  have hsum : (∑ _ ∈ A, #A ^ 2) ≤ ∑ a ∈ A, K * ∑ b ∈ A, m a b := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
    apply Nat.le_of_mul_le_mul_left _ hn.card_pos
    rw [show #A * (#A * #A ^ 2) = (#A * #A) ^ 2 by ring, ← mul_assoc #A K,
      Nat.mul_comm #A K]
    exact he.trans (Nat.mul_le_mul_right _ hk)
  obtain ⟨a, ha, hu⟩ := exists_le_of_sum_le hn hsum
  let B := A.filter (fun b => #A ≤ 2 * K * m a b)
  refine ⟨a, ha, B, filter_subset .., ?_, fun _ hb => (mem_filter.mp hb).2⟩
  have hs : (2 * K) * (∑ b ∈ A, m a b) ≤ #A * #A + #B * (2 * K * #A) := by
    calc
      _ ≤ ∑ b ∈ A, (#A + if #A ≤ 2 * K * m a b then 2 * K * #A else 0) := by
        rw [mul_sum]
        refine sum_le_sum fun b _ => ?_
        split
        · have h : m a b ≤ #A := (card_le_card inter_subset_left).trans
            (dilate_card A (show a ≠ 0 from fun e => hz (e ▸ ha))).le
          exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left ..)
        · omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
                      nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right _ hn.card_pos
  rw [mul_assoc 2 K, ← mul_assoc #B, Nat.mul_comm #B] at hs
  rw [sq] at hu
  omega

end BooleanFourierAndSunflowers.Growth
