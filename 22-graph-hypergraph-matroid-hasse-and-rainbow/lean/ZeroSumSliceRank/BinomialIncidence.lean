module
public import ZeroSumSliceRank.PivotWeights
public import ZeroSumSliceRank.ResidueJets

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {U A K : Type*} [DecidableEq U] [Field K]

def capCost (n d : ℕ) : ℕ := ∑ j ∈ range (d+1), n.choose j

def mark (K : Type*) [Field K] (S X : Finset U) : K := if S ⊆ X then 1 else 0

theorem gram_entry (G X Y : Finset U) (h : X ⊆ G) (j : ℕ) :
    (∑ S ∈ G.powersetCard j, mark K S X * mark K S Y) = (X ∩ Y).card.choose j := by
  have e : (G.powersetCard j).filter (fun S => S ⊆ X ∧ S ⊆ Y) = (X ∩ Y).powersetCard j := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨a.1.1.trans h, a.2⟩, a.1⟩⟩
  rw [← card_powersetCard, ← e, ← sum_boole]
  apply sum_congr rfl
  intro S _
  unfold mark
  split_ifs <;> simp_all

/-- A rectangular factorization with a separated diagonal needs at least one column per row. -/
theorem columns_bound {J : Type*} (D : Finset A) (T : Finset J) (v w : A → J → K)
    (h : ∀ a ∈ D, ∀ b ∈ D, ((∑ j ∈ T, v a j * w b j) ≠ 0 ↔ a = b)) :
    D.card ≤ T.card := by
  classical
  obtain ⟨s, hs, c, hn, hc, hz⟩ := pivot_weights (field_chain K) D T (fun j a => v a j)
  by_contra! he
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have e : (∑ b ∈ D, c b * ∑ j ∈ T, v b j * w a j) = 0 := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← sum_mul, hz j hj, zero_mul]
  rw [sum_eq_single_of_mem a (hs ha), hc a ha, one_mul] at e
  · exact (h a (hs ha) a (hs ha)).mpr rfl e
  intro b hb hne
  rw [not_ne_iff.mp (mt (h b hb a (hs ha)).mp hne), mul_zero]

theorem sparse_intersection (G : Finset U) (D : Finset A) (X : A → Finset U)
    (hG : ∀ a ∈ D, X a ⊆ G) (J : Finset ℕ) (c : A → ℕ → K)
    (h : ∀ a ∈ D, ∀ b ∈ D,
      ((∑ j ∈ J, c a j * (X a ∩ X b).card.choose j) ≠ 0 ↔ a = b)) :
    D.card ≤ ∑ j ∈ J, G.card.choose j := by
  let T := J.sigma fun j => G.powersetCard j
  have eq : (∑ j ∈ J, G.card.choose j) = T.card := by simp [T, card_sigma]
  rw [eq]
  apply columns_bound D T (fun a j => c a j.1 * mark K j.2 (X a))
    (fun b j => mark K j.2 (X b))
  intro a ha b hb
  simpa only [T, sum_sigma, mul_assoc, ← mul_sum, gram_entry G (X a) (X b) (hG a ha)] using
    h a ha b hb

theorem shift_choose (d x y : ℕ) :
    (∑ j ∈ range (d+1), (y.choose (d-j) : K) * x.choose j) = (x+y).choose d := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => x.choose i * y.choose k)]
  simp only [Nat.cast_sum, Nat.cast_mul]
  exact sum_congr rfl fun _ _ => mul_comm .. 

theorem modular_intersection {p : ℕ} [Fact p.Prime] (r : ℕ) (G : Finset U) (D : Finset A)
    (X : A → Finset U) (hG : ∀ a ∈ D, X a ⊆ G)
    (h : ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
      ((X a ∩ X b).card : ZMod (p^r)) ≠ (X a).card) :
    D.card ≤ capCost G.card (p^r-1) := by
  let z := fun a => ((↑(p^r-1 : ℕ) : ZMod (p^r)) - (X a).card).val
  apply sparse_intersection G D X hG (range (p^r-1+1))
    (fun a j => ((z a).choose (p^r-1-j) : ZMod p))
  intro a ha b hb
  rw [shift_choose]
  unfold z
  rw [jet_at]
  exact ⟨fun e => by_contra fun hn => h a ha b hb hn e, fun e => by simp [e]⟩

theorem avoiding_family {p : ℕ} [Fact p.Prime] (r : ℕ) (L : Finset (ZMod (p^r)))
    (G : Finset U) (F : Finset (Finset U)) (hG : ∀ X ∈ F, X ⊆ G)
    (diag : ∀ X ∈ F, (X.card : ZMod (p^r)) ∉ L)
    (off : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ((X ∩ Y).card : ZMod (p^r)) ∈ L) :
    F.card ≤ capCost G.card (p^r-1) :=
  modular_intersection (p := p) r G F id hG fun a ha b hb h e =>
    diag a ha (e ▸ off a ha b hb h)


theorem newton_step (a : K) (n j : ℕ) :
    ((n : K) - a) * n.choose j =
    ((j : K)-a) * n.choose j + (j+1 : K) * n.choose (j+1) := by
  by_cases h : j ≤ n
  · have e := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h] at e
    linear_combination -e
  simp [Nat.choose_eq_zero_of_lt (not_le.mp h),
    Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]

theorem newton_product (L : Finset K) :
    ∃ c : ℕ → K, ∀ n : ℕ, (∏ l ∈ L, ((n : K)-l)) =
      ∑ j ∈ range (L.card+1), c j * n.choose j := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert a L ha ih =>
    obtain ⟨c,hc⟩ := ih
    let f := fun j : ℕ => if j < L.card+1 then ((j : K)-a) * c j else 0
    let g := fun j : ℕ => (j : K) * c (j-1)
    refine ⟨fun j => f j + g j, fun n => ?_⟩
    rw [prod_insert ha, card_insert_of_notMem ha, hc]
    simp only [add_mul, sum_add_distrib]
    rw [sum_range_succ (fun j => f j * _), sum_range_succ' (fun j => g j * _)]
    simp only [f, g, lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.cast_zero,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (mem_range.mp hj)]
    linear_combination c j * newton_step a n j

theorem residue_product_bound (G : Finset U) (F : Finset (Finset U))
    (hG : ∀ X ∈ F, X ⊆ G) (L : Finset K)
    (diag : ∀ X ∈ F, (X.card : K) ∉ L)
    (off : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ((X ∩ Y).card : K) ∈ L) :
    F.card ≤ capCost G.card L.card := by
  classical
  obtain ⟨c,hc⟩ := newton_product L
  apply sparse_intersection G F id hG (range (L.card+1)) (fun _ => c)
  intro X hx Y hy
  rw [← hc, prod_ne_zero_iff]
  constructor
  · intro e
    by_contra h
    exact e _ (off X hx Y hy h) (sub_self _)
  rintro rfl l hl
  simp only [id, inter_self, sub_ne_zero]
  exact fun e => diag X hx (e.symm ▸ hl)

theorem colored_layer {p : ℕ} [Fact p.Prime] {C : Type*} [Fintype C]
    (r k : ℕ) (G : Finset U) (color : Finset U → C)
    (hc : ∀ X ∈ G.powersetCard k, ∀ Y ∈ G.powersetCard k, X ≠ Y →
      p^r ∣ k - (X ∩ Y).card → color X ≠ color Y) :
    G.card.choose k ≤ Fintype.card C * capCost G.card (p^r-1) := by
  classical
  rw [← card_powersetCard, card_eq_sum_card_fiberwise (f := color)
    (t := univ) (fun _ _ => mem_univ _), ← card_univ, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro c _
  apply modular_intersection (p := p) r _ _ id
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1)
  intro X hx Y hy he eq
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hy',hy''⟩ := mem_filter.mp hy
  apply hc X hx' Y hy' he _ (hx''.trans hy''.symm)
  rw [← (mem_powersetCard.mp hx').2, ← Nat.modEq_iff_dvd' (card_le_card inter_subset_left)]
  exact (ZMod.natCast_eq_natCast_iff ..).mp eq


open Module Submodule

theorem dimension_peel {J : Type*} [Fintype J] [DecidableEq A]
    (D : Finset A) (k : ℕ) (v : A → J → K)
    (pivot : ∀ E ⊆ D, E.Nonempty → ∃ B ⊆ E, B.card ≤ k ∧ ∃ x ∈ B, ∃ w : J → K,
      (∑ j, w j * v x j) ≠ 0 ∧ ∀ y ∈ E \ B, ∑ j, w j * v y j = 0) :
    D.card ≤ k * Fintype.card J := by
  let L := fun T : Finset A => span K (v '' (T : Set A))
  suffices D.card ≤ k * finrank K (L D) by
    exact this.trans (Nat.mul_le_mul_left k (by simpa [finrank_pi] using (L D).finrank_le))
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact Nat.zero_le _
    obtain ⟨B,hB,hk,x,hx,w,hn,hz⟩ := pivot D Subset.rfl hD
    have hlt : L (D \ B) < L D := by
      apply lt_of_le_not_ge (span_mono (Set.image_mono (coe_subset.mpr sdiff_subset)))
      intro e
      have hmem : v x ∈ L (D \ B) := e (subset_span ⟨x,hB hx,rfl⟩)
      apply hn
      have aux (a : J → K) (ha : a ∈ L (D \ B)) : ∑ j, w j * a j = 0 := by
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨y,hy,rfl⟩ := ha
          exact hz y hy
        | zero => simp
        | add a b _ _ ha hb => simp [mul_add, sum_add_distrib, ha, hb]
        | smul c a _ ha =>
          simp only [Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_left_comm (w _) c, ← mul_sum, ha, mul_zero]
      exact aux _ hmem
    have hb := ih _ (sdiff_ssubset hB ⟨x,hx⟩) (fun T hT => pivot T (hT.trans sdiff_subset))
    have hr := Nat.mul_le_mul_left k (Submodule.finrank_lt_finrank_of_lt hlt)
    rw [Nat.mul_succ] at hr
    have := card_sdiff_add_card_eq_card hB
    omega

theorem multi_intersection {p : ℕ} [Fact p.Prime] (r k : ℕ) (hk : 2 ≤ k)
    (G : Finset U) (F : Finset (Finset U)) (L : Finset (ZMod (p^r)))
    (hG : ∀ X ∈ F, X ⊆ G) (diag : ∀ X ∈ F, (X.card : ZMod (p^r)) ∉ L)
    (off : ∀ B ⊆ F, B.card = k →
      (↑(G.filter (fun i => ∀ X ∈ B, i ∈ X)).card : ZMod (p^r)) ∈ L) :
    F.card ≤ (k-1)*capCost G.card (p^r-1) := by
  classical
  let inter := fun B : Finset (Finset U) => G.filter fun i => ∀ X ∈ B, i ∈ X
  let d := p^r-1
  let T := (range (d+1)).sigma fun j => G.powersetCard j
  let v := fun X (j : ↥T) => mark (ZMod p) j.val.2 X
  have cnt : capCost G.card (p^r-1) = Fintype.card ↥T := by simp [capCost, T, d, card_sigma]
  rw [cnt]
  apply dimension_peel F _ v
  intro E hE hne
  let good := E.powerset.filter fun B =>
    B.Nonempty ∧ B.card ≤ k ∧ ((inter B).card : ZMod (p^r)) ∉ L
  have hsome : good.Nonempty := by
    obtain ⟨X,hX⟩ := hne
    have hi : inter {X} = X := by
      ext i
      simp [inter, and_iff_right_of_imp (fun h => hG X (hE hX) h)]
    refine ⟨{X}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hX),
      singleton_nonempty _, by simp; omega, ?_⟩⟩
    rw [hi]
    exact diag X (hE hX)
  obtain ⟨B,hB,hmax⟩ := exists_max_image good Finset.card hsome
  obtain ⟨hsub,⟨x,hx⟩,hle,hno⟩ := mem_filter.mp hB
  have hs := mem_powerset.mp hsub
  have hlt : B.card < k := lt_of_le_of_ne hle fun e => hno (off B (hs.trans hE) e)
  let Y := inter B
  let z := ((↑d : ZMod (p^r)) - Y.card).val
  let w := fun j : ↥T => (z.choose (d-j.val.1) : ZMod p) * mark (ZMod p) j.val.2 Y
  have eq (X : Finset U) : (∑ j, w j * v X j) ≠ 0 ↔
      ((Y ∩ X).card : ZMod (p^r)) = Y.card := by
    have hy : Y ⊆ G := filter_subset .. 
    change (∑ j : ↥T, (z.choose (d-j.val.1) : ZMod p) * mark (ZMod p) j.val.2 Y *
      mark (ZMod p) j.val.2 X) ≠ 0 ↔ _
    rw [← sum_subtype T (fun _ => Iff.rfl)
      (fun j => (z.choose (d-j.1) : ZMod p) * mark (ZMod p) j.2 Y * mark (ZMod p) j.2 X)]
    unfold T
    rw [sum_sigma]
    simp only [mul_assoc, ← mul_sum, gram_entry G Y X hy, shift_choose]
    exact jet_at r _ _
  refine ⟨B, hs, by omega, x, hx, w, (eq x).mpr ?_, ?_⟩
  · have e : Y ⊆ x := fun _ hi => (mem_filter.mp hi).2 x hx
    rw [inter_eq_left.mpr e]
  intro y hy
  obtain ⟨hye,hny⟩ := mem_sdiff.mp hy
  by_contra h
  have e : inter (insert y B) = Y ∩ y := by
    ext i
    simp [Y, inter, and_left_comm, and_comm]
  have hi : insert y B ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hye hs),
      insert_nonempty .., by rw [card_insert_of_notMem hny]; omega, ?_⟩
    rw [e, (eq y).mp h]
    exact hno
  have := hmax _ hi
  rw [card_insert_of_notMem hny] at this
  omega

/-- Compress all columns to a single layer before reducing the coefficients. -/
theorem uniform_columns {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (chain : ComparableDiv R) (φ : R →+* K) (G : Finset U) (F : Finset (Finset U))
    {s k : ℕ} (hs : s ≤ k) (hG : ∀ X ∈ F, X ⊆ G) (hk : ∀ X ∈ F, X.card = k)
    (c : Finset U → ℕ → K)
    (sep : ∀ X ∈ F, ∀ Y ∈ F,
      ((∑ j ∈ range (s+1), c X j * (X ∩ Y).card.choose j) ≠ 0 ↔ X = Y)) :
    F.card ≤ G.card.choose s := by
  classical
  obtain ⟨D,hD,w,hn,hw,hz⟩ := pivot_weights chain F (G.powersetCard s)
    (fun S Y => if S ⊆ Y then 1 else 0)
  rw [card_powersetCard] at hn
  by_contra! he
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have lower (S : Finset U) (ht : S.card ≤ s) :
      (∑ Y ∈ F, φ (w Y) * mark K S Y) = 0 := by
    let B := (G.powersetCard s).filter (fun T => S ⊆ T)
    have count (Y) (hy : Y ∈ F) :
        (∑ T ∈ B, if T ⊆ Y then (1 : R) else 0) =
          (if S ⊆ Y then 1 else 0) * ((k-S.card).choose (s-S.card) : R) := by
      by_cases h : S ⊆ Y
      · have e : B.filter (fun T => T ⊆ Y) = (Y.powersetCard s).filter (fun T => S ⊆ T) := by
          ext T
          simp only [B, mem_filter, mem_powersetCard]
          exact ⟨fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩,
            fun a => ⟨⟨⟨a.1.1.trans (hG Y hy),a.1.2⟩,a.2⟩,a.1.1⟩⟩
        rw [sum_boole, e, card_filter_powersetCard_subset _ _ _ h ht, hk Y hy, ite_eq_left h, one_mul]
      rw [ite_eq_right h, zero_mul]
      exact sum_eq_zero fun _ hT => ite_eq_right fun sub => h ((mem_filter.mp hT).2.trans sub)
    have eq : (∑ Y ∈ F, w Y * if S ⊆ Y then 1 else 0) *
        ((k-S.card).choose (s-S.card) : R) = 0 := by
      rw [sum_mul]
      trans ∑ Y ∈ F, ∑ T ∈ B, w Y * if T ⊆ Y then 1 else 0
      · apply sum_congr rfl
        intro Y hy
        rw [mul_assoc, ← count _ hy, mul_sum]
      rw [sum_comm]
      exact sum_eq_zero fun T hT => hz T (mem_filter.mp hT).1
    have hnz : ((k-S.card).choose (s-S.card) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le_sub_right hs _)).ne'
    have e := congrArg φ ((mul_eq_zero.mp eq).resolve_right hnz)
    simpa [mark, apply_ite φ] using e
  have each (j : ℕ) (hj : j ∈ range (s+1)) :
      (∑ Y ∈ F, φ (w Y) * ((X ∩ Y).card.choose j : K)) = 0 := by
    simp_rw [← gram_entry G X _ (hG X (hD hx)), mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hS
    simp_rw [mul_left_comm (φ (w _)) (mark K S X), ← mul_sum]
    rw [lower S (by rw [(mem_powersetCard.mp hS).2]; exact Nat.le_of_lt_succ (mem_range.mp hj)),
      mul_zero]
  have e : (∑ Y ∈ F, φ (w Y) * ∑ j ∈ range (s+1), c X j * (X ∩ Y).card.choose j) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    simp_rw [mul_left_comm (φ (w _)) (c X j), ← mul_sum]
    rw [each j hj, mul_zero]
  rw [sum_eq_single_of_mem X (hD hx), hw X hx, map_one, one_mul] at e
  · exact (sep X (hD hx) X (hD hx)).mpr rfl e
  intro Y hy hne
  rw [not_ne_iff.mp (mt (sep X (hD hx) Y hy).mp (Ne.symm hne)), mul_zero]

theorem uniform_modular {p : ℕ} [Fact p.Prime] (r k : ℕ) (hs : p^r-1 ≤ k)
    (G : Finset U) (F : Finset (Finset U))
    (hG : ∀ X ∈ F, X ⊆ G) (hk : ∀ X ∈ F, X.card = k)
    (off : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ((X ∩ Y).card : ZMod (p^r)) ≠ k) :
    F.card ≤ G.card.choose (p^r-1) := by
  let z := ((↑(p^r-1 : ℕ) : ZMod (p^r)) - k).val
  apply uniform_columns (R := ℤ_[p]) ValuationRing.dvd_total PadicInt.toZMod G F hs hG hk
    (fun _ j => (z.choose (p^r-1-j) : ZMod p))
  intro X hx Y hy
  rw [shift_choose]
  unfold z
  rw [jet_at]
  exact ⟨fun e => by_contra fun h => off X hx Y hy h e, fun e => by rw [← e, inter_self, hk X hx]⟩

theorem uniform_intersections (G : Finset U) (F : Finset (Finset U)) (L : Finset ℚ)
    (k : ℕ) (hs : L.card ≤ k) (hG : ∀ X ∈ F, X ⊆ G) (hk : ∀ X ∈ F, X.card = k)
    (hd : (k : ℚ) ∉ L)
    (off : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ((X ∩ Y).card : ℚ) ∈ L) :
    F.card ≤ G.card.choose L.card := by
  obtain ⟨c,hc⟩ := newton_product L
  apply uniform_columns (field_chain ℚ) (RingHom.id ℚ) G F hs hG hk (fun _ => c)
  intro X hx Y hy
  rw [← hc, prod_ne_zero_iff]
  constructor
  · exact fun e => by_contra fun h => e _ (off X hx Y hy h) (sub_self _)
  rintro rfl l hl
  rw [inter_self, hk X hx, sub_ne_zero]
  exact fun e => hd (e.symm ▸ hl)

theorem uniform_prime {p : ℕ} [Fact p.Prime] (G : Finset U) (F : Finset (Finset U))
    (L : Finset (ZMod p)) (k : ℕ) (hs : L.card ≤ k) (hG : ∀ X ∈ F, X ⊆ G)
    (hk : ∀ X ∈ F, X.card = k) (hd : (k : ZMod p) ∉ L)
    (off : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ((X ∩ Y).card : ZMod p) ∈ L) :
    F.card ≤ G.card.choose L.card := by
  obtain ⟨c,hc⟩ := newton_product L
  apply uniform_columns (R := ℤ_[p]) ValuationRing.dvd_total PadicInt.toZMod G F hs hG hk
    (fun _ => c)
  intro X hx Y hy
  rw [← hc, prod_ne_zero_iff]
  constructor
  · exact fun e => by_contra fun h => e _ (off X hx Y hy h) (sub_self _)
  rintro rfl l hl
  rw [inter_self, hk X hx, sub_ne_zero]
  exact fun e => hd (e.symm ▸ hl)

theorem uniform_colors {p : ℕ} [Fact p.Prime] {C : Type*} [Fintype C]
    (r k : ℕ) (hs : p^r-1 ≤ k) (G : Finset U) (color : Finset U → C)
    (hc : ∀ X ∈ G.powersetCard k, ∀ Y ∈ G.powersetCard k, X ≠ Y →
      p^r ∣ k - (X ∩ Y).card → color X ≠ color Y) :
    G.card.choose k ≤ Fintype.card C * G.card.choose (p^r-1) := by
  classical
  rw [← card_powersetCard, card_eq_sum_card_fiberwise (f := color)
    (t := univ) (fun _ _ => mem_univ _), ← card_univ, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro c _
  apply uniform_modular r k hs G _
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1)
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
  intro X hx Y hy he eq
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hy',hy''⟩ := mem_filter.mp hy
  apply hc X hx' Y hy' he _ (hx''.trans hy''.symm)
  rw [← Nat.modEq_iff_dvd' ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hx').2)]
  exact (ZMod.natCast_eq_natCast_iff ..).mp eq

end ZeroSumSliceRank
