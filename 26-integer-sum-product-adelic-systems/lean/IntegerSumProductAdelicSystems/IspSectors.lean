import IntegerSumProductAdelicSystems.IspTree
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def slope (x : ℚ × ℚ) := x.2 / x.1

def ray (A : Finset ℚ) (r : ℚ) := (A ×ˢ A).filter fun x => slope x = r

def pointSum (x : (ℚ × ℚ) × (ℚ × ℚ)) := (x.1.1 + x.2.1, x.1.2 + x.2.2)

theorem ray_data {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a)
    {r : ℚ} {x : ℚ × ℚ} (h : x ∈ ray A r) : 0 < x.1 ∧ x.2 = r * x.1 := by
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp h
  have hp := ha _ (Finset.mem_product.mp hx).1
  exact ⟨hp, (div_eq_iff hp.ne').mp he⟩

theorem sector_bounds {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a)
    {r s : ℚ} (hrs : r < s) {x : (ℚ × ℚ) × (ℚ × ℚ)}
    (h : x ∈ ray A r ×ˢ ray A s) :
    r < slope (pointSum x) ∧ slope (pointSum x) < s := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
  obtain ⟨hp,he⟩ := ray_data ha h₁
  obtain ⟨hq,hf⟩ := ray_data ha h₂
  simp only [slope, pointSum, he, hf, lt_div_iff₀ (add_pos hp hq), div_lt_iff₀ (add_pos hp hq),
    mul_add]
  exact ⟨add_lt_add_right (mul_lt_mul_of_pos_right hrs hq) _,
    add_lt_add_left (mul_lt_mul_of_pos_right hrs hp) _⟩

theorem sector_injective {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a)
    {r s : ℚ} (hrs : r < s) : Set.InjOn pointSum ↑(ray A r ×ˢ ray A s) := by
  intro x hx y hy he
  have h₁ : x.1.1 + x.2.1 = y.1.1 + y.2.1 := congrArg Prod.fst he
  have h₂ : x.1.2 + x.2.2 = y.1.2 + y.2.2 := congrArg Prod.snd he
  obtain ⟨xa,xb⟩ := Finset.mem_product.mp hx
  obtain ⟨ya,yb⟩ := Finset.mem_product.mp hy
  have a := (ray_data ha xa).2
  have b := (ray_data ha xb).2
  have c := (ray_data ha ya).2
  have d := (ray_data ha yb).2
  rw [a,b,c,d] at h₂
  have h₃ : (s-r) * (x.1.1-y.1.1) = 0 := by
    linarith only [h₂, congrArg (s * ·) h₁]
  have h₄ := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hrs.ne'))
  have h₅ : x.2.1 = y.2.1 := by rw [h₄] at h₁; exact add_left_cancel h₁
  exact Prod.ext (Prod.ext h₄ (by rw [a,c,h₄])) (Prod.ext h₅ (by rw [b,d,h₅]))

theorem one_ray {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a) (r : ℚ) :
    (ray A r).card ≤ (pairs A A (· + ·)).card := by
  by_cases h : A.Nonempty
  · obtain ⟨a,ha'⟩ := h
    apply Finset.card_le_card_of_injOn (fun x : ℚ × ℚ => x.1+a)
    · intro x hx
      exact mem_pairs.mpr ⟨_, (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1, a,ha',rfl⟩
    intro x hx y hy e
    have hxy : x.1 = y.1 := add_right_cancel e
    exact Prod.ext hxy (by rw [(ray_data ha hx).2, (ray_data ha hy).2, hxy])
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, ray]

theorem adjacent_sectors {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a)
    (R : Finset ℚ) (hR : R.Nonempty) (L : ℕ)
    (hL : ∀ r ∈ R, L ≤ (ray A r).card ∧ (ray A r).card ≤ 2*L) :
    (∑ r ∈ R, (ray A r).card ^ 2) ≤ 5 * (pairs A A (· + ·)).card ^ 2 := by
  let B := R.erase (R.max' hR)
  have hex : ∀ r : ℚ, ∃ s : ℚ, r ∈ B →
      s ∈ R ∧ r < s ∧ ∀ t ∈ R, r < t → s ≤ t := by
    intro r
    by_cases hr : r ∈ B
    · have hn : (R.filter fun t => r < t).Nonempty :=
        ⟨_, Finset.mem_filter.mpr ⟨R.max'_mem hR,R.lt_max'_of_mem_erase_max' hR hr⟩⟩
      obtain ⟨s,hs,hm⟩ := Finset.exists_min_image _ id hn
      exact ⟨s, fun _ => ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2,
        fun t ht he => hm t (Finset.mem_filter.mpr ⟨ht,he⟩)⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose nextRay hn using hex
  let C := fun r => (ray A r ×ˢ ray A (nextRay r)).image pointSum
  have hw : ∀ r ∈ B, ∀ z ∈ C r, r < slope z ∧ slope z < nextRay r := by
    intro r hr z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact sector_bounds ha (hn r hr).2.1 hx
  have hd : (↑B : Set ℚ).PairwiseDisjoint C := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro z hz hzs
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge ((hn r hr).2.2 s (Finset.mem_of_mem_erase hs) h))
        ((hw s hs z hzs).1.trans (hw r hr z hz).2)
    · exact (not_lt_of_ge ((hn s hs).2.2 r (Finset.mem_of_mem_erase hr) h))
        ((hw r hr z hz).1.trans (hw s hs z hzs).2)
  let T := pairs A A (· + ·)
  have hsub : B.biUnion C ⊆ T ×ˢ T := by
    intro z hz
    obtain ⟨r,_,hc⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1
    exact Finset.mem_product.mpr ⟨mem_pairs.mpr ⟨_,h₁,_,h₃,rfl⟩, mem_pairs.mpr ⟨_,h₂,_,h₄,rfl⟩⟩
  have hsum : (∑ r ∈ B, (ray A r).card ^ 2) ≤ 4 * T.card ^ 2 := by
    have ht := Finset.card_le_card hsub
    rw [Finset.card_biUnion hd, Finset.card_product, ← sq] at ht
    apply le_trans _ (Nat.mul_le_mul_left 4 ht)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    unfold C
    rw [Finset.card_image_of_injOn (sector_injective ha (hn r hr).2.1), Finset.card_product]
    have hu := (hL r (Finset.mem_of_mem_erase hr)).2
    have hv := (hL (nextRay r) (hn r hr).1).1
    nlinarith only [Nat.mul_le_mul_left (ray A r).card hu, Nat.mul_le_mul_left (ray A r).card hv]
  rw [← Finset.sum_erase_add _ _ (R.max'_mem hR)]
  have hlast := Nat.pow_le_pow_left (one_ray ha (R.max' hR)) 2
  exact (Nat.add_le_add hsum hlast).trans (by unfold T; omega)

theorem dyadic_ratio_energy {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a)
    (k : ℕ) (R : Finset ℚ) (hb : ∀ r ∈ R, (ray A r).card < 2^k) :
    (∑ r ∈ R, (ray A r).card ^ 2) ≤ k * (5 * (pairs A A (· + ·)).card ^ 2) := by
  induction k generalizing R with
  | zero =>
    rw [Finset.sum_eq_zero (fun r hr => by
      have he := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hb r hr))
      rw [he]; rfl), zero_mul]
  | succ k ih =>
    rw [← Finset.sum_filter_add_sum_filter_not R (fun r => (ray A r).card < 2^k), Nat.succ_mul]
    apply Nat.add_le_add (ih _ fun _ h => (Finset.mem_filter.mp h).2)
    by_cases hn : (R.filter fun r => ¬ (ray A r).card < 2^k).Nonempty
    · apply adjacent_sectors ha _ hn (2^k)
      intro r hr
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hr
      exact ⟨le_of_not_gt h₂, by rw [Nat.mul_comm, ← pow_succ]; exact (hb r h₁).le⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      exact Nat.zero_le _

end IntegerSumProductAdelicSystems
