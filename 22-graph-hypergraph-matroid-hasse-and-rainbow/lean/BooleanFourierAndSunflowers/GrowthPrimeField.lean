module
public import BooleanFourierAndSunflowers.GrowthProjection

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {K : ℕ}

theorem dilate_sum_bound (A : Finset (ZMod p)) (a : ZMod p) :
    #(dilate A a + dilate A a) ≤ #(A + A) := by
  suffices h : dilate A a + dilate A a ⊆ dilate (A + A) a from
    (card_le_card h).trans card_image_le
  intro x hx
  obtain ⟨_, hu, _, hv, rfl⟩ := mem_add.mp hx
  obtain ⟨u, hu', rfl⟩ := mem_image.mp hu
  obtain ⟨v, hv', rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨u + v, add_mem_add hu' hv', mul_add ..⟩

theorem dilate_difference_bound (hn : A.Nonempty) (hs : #(A + A) ≤ K * #A)
    {a b : ZMod p} (hu : #A ≤ 2 * K * #(dilate A a ∩ dilate A b)) :
    #(dilate A a - dilate A b) ≤ 2 * K ^ 3 * #A := by
  let X := dilate A a
  let Y := dilate A b
  have he : #(X - Y) * #(X ∩ Y) ≤ (K * #A) * (K * #A) := by
    apply (ruzsa_triangle_inequality_sub_add_add X (X ∩ Y) Y).trans
    exact Nat.mul_le_mul
      ((card_le_card (add_subset_add Subset.rfl inter_subset_left)).trans
        ((dilate_sum_bound A a).trans hs))
      ((card_le_card (add_subset_add Subset.rfl inter_subset_right)).trans
        ((dilate_sum_bound A b).trans hs))
  apply Nat.le_of_mul_le_mul_right _ hn.card_pos
  calc
    _ ≤ #(X - Y) * (2 * K * #(X ∩ Y)) := Nat.mul_le_mul_left _ hu
    _ ≤ 2 * K * (K * #A * (K * #A)) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ he
    _ = _ := by ring

def fourDilates (A : Finset (ZMod p)) (a b c d : ZMod p) :=
  (dilate A a ∪ dilate A b) ∪ (dilate A c ∪ dilate A d)

theorem triple_sub_triple {T U : Finset (ZMod p)} (hn : T.Nonempty) {N : ℕ}
    (h : #(T - U) ≤ N * #T) :
    #(U + U + U - (U + U + U)) ≤ N ^ 6 * #T := by
  have he := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hn U 3 3
  have hq : ((T - U).card : ℚ≥0) / #T ≤ N :=
    (div_le_iff₀ (by positivity : (0 : ℚ≥0) < #T)).mpr (by exact_mod_cast h)
  rw [succ_nsmul, succ_nsmul, one_nsmul] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 6)
    (by positivity))
  exact_mod_cast hu

theorem four_upper (hn : A.Nonempty) (hs : #(A + A) ≤ K * #A)
    {t : ZMod p} (ht : t ≠ 0) {a b c d : ZMod p}
    (hr : ∀ z ∈ B, #A ≤ 2 * K * #(dilate A t ∩ dilate A z))
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
    let U := fourDilates A a b c d
    #(U + U + U - (U + U + U)) ≤ (8 * K ^ 3) ^ 6 * #A := by
  let T := dilate A t
  have hT : #T = #A := dilate_card A ht
  have hne : T.Nonempty := card_pos.mp (hT.symm ▸ hn.card_pos)
  have h : ∀ z ∈ B, #(T - dilate A z) ≤ 2 * K ^ 3 * #A :=
    fun z hz => dilate_difference_bound hn hs (hr z hz)
  have hpair : ∀ u ∈ B, ∀ v ∈ B, #(T - (dilate A u ∪ dilate A v)) ≤ 4 * K ^ 3 * #A := by
    intro u hu v hv
    rw [sub_union]
    refine (card_union_le ..).trans ((Nat.add_le_add (h u hu) (h v hv)).trans ?_)
    exact (by ring : _ = 4 * K ^ 3 * #A).le
  have hu : #(T - fourDilates A a b c d) ≤ 8 * K ^ 3 * #T := by
    rw [fourDilates, sub_union, hT]
    refine (card_union_le ..).trans ((Nat.add_le_add (hpair a ha b hb) (hpair c hc d hd)).trans ?_)
    exact (by ring : _ = 8 * K ^ 3 * #A).le
  exact (triple_sub_triple hne hu).trans (by rw [hT])

theorem four_lower (hba : B ⊆ A)
    {a b c d r : ZMod p} (hcd : c ≠ d) (hr : r * (c - d) = a - b) :
    let U := fourDilates A a b c d
    #((B ×ˢ B).image (project (r + 1))) ≤ #(U + U + U - (U + U + U)) := by
  let U := fourDilates A a b c d
  refine card_le_card_of_injOn ((c - d) * ·) ?_ (fun _ _ _ _ he => mul_left_cancel₀ (sub_ne_zero.mpr hcd) he)
  intro z hz
  obtain ⟨⟨x,y⟩, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hy⟩ := mem_product.mp hx
  have hA : a * y ∈ U := mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (hba hy)))
  have hB : b * y ∈ U := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (hba hy)))
  have hC : ∀ z ∈ B, c * z ∈ U := fun _ h => mem_union_right _
    (mem_union_left _ (mem_image_of_mem _ (hba h)))
  have hD : ∀ z ∈ B, d * z ∈ U := fun _ h => mem_union_right _
    (mem_union_right _ (mem_image_of_mem _ (hba h)))
  refine mem_sub.mpr ⟨_, add_mem_add (add_mem_add (hC x hx) hA) (hC y hy),
                      _, add_mem_add (add_mem_add (hD x hx) hB) (hD y hy), ?_⟩
  calc
    _ = (c - d) * x + (a - b) * y + (c - d) * y := by ring
    _ = _ := by rw [← hr]; unfold project; ring

theorem prime_field_growth (hn : A.Nonempty) (hz : 0 ∉ A) (hp : #A ^ 2 ≤ p)
    (hk : 0 < K) (hs : #(A + A) ≤ K * #A) (hm : #(A * A) ≤ K * #A) :
    #A ≤ 2 ^ 21 * K ^ 20 := by
  obtain ⟨t, ht, B, hba, hsize, hrich⟩ := rich_dilates hn hz hm
  by_cases hb : #B ≤ 2
  · have hk' : K ≤ K ^ 20 := by simpa using (Nat.pow_le_pow_right hk (by decide : 1 ≤ 20))
    have := hsize.trans (Nat.mul_le_mul_left _ hb)
    omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, r, hcd, hr, hproj⟩ :=
    pivot (not_le.mp hb) ((Nat.pow_le_pow_left (card_le_card hba) 2).trans hp)
  have htn : t ≠ 0 := fun e => hz (e ▸ ht)
  have he := (four_lower hba hcd hr).trans (four_upper hn hs htn hrich ha hb hc hd)
  apply Nat.le_of_mul_le_mul_right _ hn.card_pos
  calc
    #A * #A = #A ^ 2 := (sq _).symm
    _ ≤ (2 * K * #B) ^ 2 := Nat.pow_le_pow_left hsize 2
    _ = (2 * K) ^ 2 * #B ^ 2 := mul_pow ..
    _ ≤ (2 * K) ^ 2 * (2 * ((8 * K ^ 3) ^ 6 * #A)) :=
      Nat.mul_le_mul_left _ (hproj.trans (Nat.mul_le_mul_left _ he))
    _ = _ := by ring

/-- A slope pivot bound over a prime field, including zero and the empty set. -/
theorem glibichuk_konyagin (A : Finset (ZMod p)) (hp : #A ^ 2 ≤ p) :
    #A ^ 21 ≤ 2 ^ 62 * max #(A + A) #(A * A) ^ 20 := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  let M := max #(A + A) #(A * A)
  have hM : #A ≤ M := (card_le_card_add_right hn).trans (le_max_left ..)
  let D := A.erase 0
  have hd : D ⊆ A := erase_subset ..
  have hd' : #A ≤ #D + 1 := by
    by_cases h : (0 : ZMod p) ∈ A
    · rw [show #D = #A - 1 from card_erase_of_mem h]; omega
    · rw [show D = A from erase_eq_of_notMem h]; omega
  rcases D.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at hd'
    have hu : #A = 1 := by have := hn.card_pos; omega
    have hu' : 1 ≤ M ^ 20 := Nat.one_le_pow _ _ (hn.card_pos.trans_le hM)
    change #A ^ 21 ≤ 2 ^ 62 * M ^ 20
    rw [hu, one_pow]
    exact (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right _ hu')
  let K := M / #D + 1
  have h1 : #D ≤ M := (card_le_card hd).trans hM
  have h2 : M ≤ K * #D := by
    have he := Nat.div_add_mod M #D
    have hh := Nat.mod_lt M hne.card_pos
    unfold K
    rw [add_mul, one_mul, Nat.mul_comm (M / #D)]
    omega
  have h3 : K * #D ≤ 2 * M := by
    unfold K
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self M #D
    omega
  have hs := (card_le_card (add_subset_add hd hd)).trans ((le_max_left ..).trans h2)
  have hm := (card_le_card (mul_subset_mul hd hd)).trans ((le_max_right ..).trans h2)
  have hg := prime_field_growth hne (notMem_erase _ _)
    ((Nat.pow_le_pow_left (card_le_card hd) 2).trans hp) (Nat.succ_pos _) hs hm
  have ha : #A ≤ 2 * #D := by have := hne.card_pos; omega
  calc
    _ ≤ (2 * #D) ^ 21 := Nat.pow_le_pow_left ha _
    _ = 2 ^ 21 * #D ^ 20 * #D := by ring
    _ ≤ 2 ^ 21 * #D ^ 20 * (2 ^ 21 * K ^ 20) := Nat.mul_le_mul_left _ hg
    _ = 2 ^ 42 * (K * #D) ^ 20 := by ring
    _ ≤ 2 ^ 42 * (2 * M) ^ 20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 20)
    _ = 2 ^ 62 * M ^ 20 := by ring

end BooleanFourierAndSunflowers.Growth
