module
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

def slope (x : ℝ × ℝ) : ℝ := x.1 / x.2
def ray (A : Finset ℝ) (r : ℝ) := (A ×ˢ A).filter fun x => slope x = r
def slopes (A : Finset ℝ) := (A ×ˢ A).image slope

variable {A : Finset ℝ} {r s : ℝ}

theorem ray_spec (h : ∀ a ∈ A, 0 < a) {x : ℝ × ℝ} (hx : x ∈ ray A r) :
    x.1 ∈ A ∧ x.2 ∈ A ∧ 0 < x.2 ∧ x.1 = r * x.2 := by
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hx, hy⟩ := mem_product.mp hx
  exact ⟨hx, hy, h _ hy, (div_eq_iff (h _ hy).ne').mp he⟩

theorem ray_bound (h : ∀ a ∈ A, 0 < a) (r : ℝ) : #(ray A r) ≤ #A := by
  refine card_le_card_of_injOn Prod.snd (fun x hx => (ray_spec h hx).2.1) ?_
  intro x hx y hy he
  exact Prod.ext (by rw [(ray_spec h hx).2.2.2, (ray_spec h hy).2.2.2, he]) he

theorem energy_slopes (h : ∀ a ∈ A, 0 < a) :
    A.mulEnergy A = ∑ r ∈ slopes A, #(ray A r) ^ 2 := by
  let Q := (A ×ˢ A) ×ˢ A ×ˢ A
  let D := Q.filter fun x => slope x.1 = slope x.2
  rw [mulEnergy_eq_card_filter]
  calc
    _ = #D := by
      let e : (ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ :=
        fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))
      refine card_bij' (fun x _ => e x) (fun x _ => e x) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      · rintro ⟨⟨a, b⟩, c, d⟩ hx
        simp only [mem_filter, mem_product] at hx
        obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := hx
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mk_mem_product ha hd, mk_mem_product hc hb⟩,
          (div_eq_div_iff (h _ hd).ne' (h _ hb).ne').mpr he⟩
      · rintro ⟨⟨a, b⟩, c, d⟩ hx
        obtain ⟨hu, hv⟩ := mem_filter.mp hx
        simp only [Q, mem_product] at hu
        change a / b = c / d at hv
        obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := And.intro hu hv
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mk_mem_product ha hd, mk_mem_product hc hb⟩,
          (div_eq_div_iff (h _ hb).ne' (h _ hd).ne').mp he⟩
    _ = _ := by
      have hm : ∀ x ∈ D, slope x.1 ∈ slopes A := fun _ hx =>
        mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1
      rw [← filter_eq_self.mpr hm, ← sum_card_fiberwise_eq_card_filter]
      refine sum_congr rfl (fun t _ => ?_)
      rw [sq, ← card_product]
      congr 1
      ext x
      simp only [D, Q, ray, mem_filter, mem_product]
      grind

def strip (A : Finset ℝ) (r s : ℝ) := ((ray A r) ×ˢ ray A s).image fun x => x.1 + x.2

theorem card_strip (h : ∀ a ∈ A, 0 < a) (hrs : r < s) :
    #(strip A r s) = #(ray A r) * #(ray A s) := by
  rw [strip, ← card_product, card_image_iff]
  intro x hx y hy he
  obtain ⟨hx, hx'⟩ := mem_product.mp hx
  obtain ⟨hy, hy'⟩ := mem_product.mp hy
  have hx1 := (ray_spec h hx).2.2.2
  have hx2 := (ray_spec h hx').2.2.2
  have hy1 := (ray_spec h hy).2.2.2
  have hy2 := (ray_spec h hy').2.2.2
  have he1 : x.1.1 + x.2.1 = y.1.1 + y.2.1 := congrArg Prod.fst he
  have he2 : x.1.2 + x.2.2 = y.1.2 + y.2.2 := congrArg Prod.snd he
  rw [hx1, hx2, hy1, hy2] at he1
  have hi : x.1.2 = y.1.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs.ne)
    linarith only [he1, congrArg (s * ·) he2]
  have hj : x.2.2 = y.2.2 := by rw [hi] at he2; exact add_left_cancel he2
  exact Prod.ext (Prod.ext (by rw [hx1, hy1, hi]) hi) (Prod.ext (by rw [hx2, hy2, hj]) hj)

theorem strip_spec (h : ∀ a ∈ A, 0 < a) (hrs : r < s)
    {z : ℝ × ℝ} (hz : z ∈ strip A r s) :
    z ∈ (A + A) ×ˢ (A + A) ∧ r < slope z ∧ slope z < s := by
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hx1, hx2, hxp, he⟩ := ray_spec h hx
  obtain ⟨hy1, hy2, hyp, he'⟩ := ray_spec h hy
  refine ⟨mk_mem_product (add_mem_add hx1 hy1) (add_mem_add hx2 hy2), ?_⟩
  change r < (x.1 + y.1) / (x.2 + y.2) ∧ (x.1 + y.1) / (x.2 + y.2) < s
  rw [he, he', lt_div_iff₀ (add_pos hxp hyp), div_lt_iff₀ (add_pos hxp hyp), mul_add, mul_add]
  exact ⟨add_lt_add_right (mul_lt_mul_of_pos_right hrs hyp) _,
    add_lt_add_left (mul_lt_mul_of_pos_right hrs hxp) _⟩

/-- Pack adjacent pairs of rays, retaining a strict lower slope for induction. -/
theorem pack (h : ∀ a ∈ A, 0 < a) (S : Finset ℝ) (m : ℕ)
    (hS : ∀ r ∈ S, m ≤ #(ray A r)) :
    ∃ U ⊆ (A + A) ×ˢ (A + A), #S * m ^ 2 ≤ #U + m ^ 2 ∧
      ∀ l : ℝ, (∀ r ∈ S, l ≤ r) → ∀ z ∈ U, l < slope z := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨∅, empty_subset _, by simp⟩
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, empty_subset _, by simp⟩
    obtain ⟨U, hu, hcard, hlo⟩ := ih fun r hr => hS r (mem_insert_of_mem hr)
    let b := S.min' hn
    have hb : b ∈ S := S.min'_mem hn
    have hab := ha b hb
    have hb' := hlo b (fun r hr => S.min'_le r hr)
    have hd : Disjoint (strip A a b) U := disjoint_left.mpr fun z hz hz' =>
      (strip_spec h hab hz).2.2.not_ge (hb' z hz').le
    refine ⟨strip A a b ∪ U, union_subset (fun _ hx => (strip_spec h hab hx).1) hu, ?_, ?_⟩
    · have hstep := Nat.mul_le_mul (hS a (mem_insert_self ..)) (hS b (mem_insert_of_mem hb))
      rw [card_union_of_disjoint hd, card_strip h hab, card_insert_of_notMem
        (fun ha' => (ha a ha').false), add_mul, one_mul, sq]
      rw [sq] at hcard
      omega
    · intro l hl z hz
      rcases mem_union.mp hz with hz | hz
      · exact (hl a (mem_insert_self ..)).trans_lt (strip_spec h hab hz).2.1
      · exact hlo l (fun r hr => hl r (mem_insert_of_mem hr)) z hz

theorem level_bound (h : ∀ a ∈ A, 0 < a) (hA : A.Nonempty) (S : Finset ℝ) (i : ℕ)
    (hs : S ⊆ slopes A)
    (hS : ∀ r ∈ S, Nat.log 2 #(ray A r) = i) (hi : i ≤ Nat.log 2 #A) :
    ∑ r ∈ S, #(ray A r) ^ 2 ≤ 8 * #(A + A) ^ 2 := by
  have h0 : ∀ r ∈ S, #(ray A r) ≠ 0 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hs hr)
    exact card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨U, hu, hcard, _⟩ := pack h S (2 ^ i) fun r hr =>
    Nat.pow_le_of_le_log (h0 r hr) (hS r hr).ge
  have hu' := card_le_card hu
  rw [card_product, ← sq] at hu'
  have hm : 2 ^ i ≤ #(A + A) := (Nat.pow_le_of_le_log hA.card_pos.ne' hi).trans
    (card_le_card_add_right hA)
  calc
    _ ≤ ∑ _ ∈ S, (2 ^ (i + 1)) ^ 2 := sum_le_sum fun r hr => Nat.pow_le_pow_left
      (by simpa only [hS r hr] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) #(ray A r)).le) 2
    _ = 4 * (#S * (2 ^ i) ^ 2) := by rw [sum_const, smul_eq_mul, pow_succ 2 i]; ring
    _ ≤ _ := by have := Nat.pow_le_pow_left hm 2; omega

theorem solymosi_energy (h : ∀ a ∈ A, 0 < a) :
    A.mulEnergy A ≤ 8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  let d := fun r => Nat.log 2 #(ray A r)
  have he : ∀ r ∈ slopes A, d r ∈ range (Nat.log 2 #A + 1) := fun r _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ray_bound h r)))
  rw [energy_slopes h, ← sum_fiberwise_of_maps_to he]
  refine (sum_le_sum (g := fun _ => 8 * #(A + A) ^ 2) (fun i hi =>
    level_bound h hn _ i (filter_subset ..) (fun _ hr => (mem_filter.mp hr).2)
      (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_const, smul_eq_mul, card_range]
  rw [← mul_assoc, Nat.mul_comm _ 8]

theorem solymosi_positive (h : ∀ a ∈ A, 0 < a) :
    #A ^ 4 ≤ 8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 * #(A * A) := by
  have hk := le_card_mul_mul_mulEnergy A A
  rw [← pow_add, Nat.mul_comm #(A * A)] at hk
  exact hk.trans (Nat.mul_le_mul_right _ (solymosi_energy h))

theorem large_positive (hA : 2 ≤ #A) :
    ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ #A ≤ 3 * #B ∧ #B ≤ #A ∧
      #(B + B) ≤ #(A + A) ∧ #(B * B) ≤ #(A * A) := by
  let P := A.filter fun x => 0 < x
  let N := A.filter fun x => x < 0
  have hp : P ⊆ A := filter_subset ..
  have hn : N ⊆ A := filter_subset ..
  have hsum : #A ≤ #P + #N + 1 := by
    have hs : A ⊆ insert 0 (P ∪ N) := by
      intro a ha
      rcases lt_trichotomy a 0 with h | rfl | h
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha, h⟩))
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha, h⟩))
    exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  rcases le_total #N #P with h | h
  · exact ⟨P, fun _ hx => (mem_filter.mp hx).2, by omega, card_le_card hp,
      card_le_card (add_subset_add hp hp), card_le_card (mul_subset_mul hp hp)⟩
  · refine ⟨-N, ?_, by rw [card_neg]; omega, by rw [card_neg]; exact card_le_card hn, ?_, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_neg.mp hb
      exact neg_pos.mpr (mem_filter.mp hx).2
    · apply card_le_card_of_injOn Neg.neg _ neg_injective.injOn
      intro x hx
      obtain ⟨_, hu, _, hv, rfl⟩ := mem_add.mp hx
      obtain ⟨u, hu1, rfl⟩ := mem_neg.mp hu
      obtain ⟨v, hv1, rfl⟩ := mem_neg.mp hv
      simpa only [neg_add_rev, neg_neg] using! add_mem_add (hn hv1) (hn hu1)
    · apply card_le_card
      intro x hx
      obtain ⟨_, hu, _, hv, rfl⟩ := mem_mul.mp hx
      obtain ⟨u, hu1, rfl⟩ := mem_neg.mp hu
      obtain ⟨v, hv1, rfl⟩ := mem_neg.mp hv
      rw [neg_mul_neg]
      exact mul_mem_mul (hn hu1) (hn hv1)

theorem solymosi (A : Finset ℝ) :
    #A ^ 4 ≤ 648 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 * #(A * A) := by
  by_cases hA : 2 ≤ #A
  · obtain ⟨B, hb, hl, hu, hs, hp⟩ := large_positive hA
    calc
      _ ≤ (3 * #B) ^ 4 := Nat.pow_le_pow_left hl _
      _ = 3 ^ 4 * #B ^ 4 := mul_pow ..
      _ ≤ 3 ^ 4 * (8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 * #(A * A)) := by
        refine Nat.mul_le_mul_left _ ((solymosi_positive hb).trans ?_)
        exact Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hu) _))
          (Nat.pow_le_pow_left hs _)) hp
      _ = _ := by ring
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  have he : #A = 1 := by have := hn.card_pos; omega
  have hh : 0 < #(A + A) := (hn.add hn).card_pos
  have hh' : 0 < #(A * A) := (hn.mul hn).card_pos
  rw [he, one_pow]
  exact Nat.one_le_of_lt (by positivity)

theorem solymosi_max (hA : 2 ≤ #A) :
    #A ^ 4 ≤ 1296 * Nat.clog 2 #A * (max #(A + A) #(A * A)) ^ 3 := by
  have hl : 648 * (Nat.log 2 #A + 1) ≤ 1296 * Nat.clog 2 #A := by
    have := Nat.log_le_clog 2 #A
    have := Nat.clog_pos (by decide : 1 < 2) hA
    omega
  refine (solymosi A).trans ?_
  rw [pow_succ _ 2, ← mul_assoc (1296 * _)]
  exact Nat.mul_le_mul (Nat.mul_le_mul hl (Nat.pow_le_pow_left (le_max_left _ _) _)) (le_max_right _ _)

end BooleanFourierAndSunflowers.Growth
