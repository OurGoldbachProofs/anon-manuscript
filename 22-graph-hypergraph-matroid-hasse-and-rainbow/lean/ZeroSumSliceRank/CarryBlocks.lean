module
public import ZeroSumSliceRank.DisjointPeeling
public import ZeroSumSliceRank.ZeroThreshold
public import ZeroSumSliceRank.ProductObstructions

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

def Threshold (n q b : ℕ) : Prop := ∀ (A : Type) (D : Finset A) (v : A → Fin n → ZMod q),
  FreeOf q D v → D.card ≤ b

theorem counting_threshold (n q : ℕ) (hq : 0 < q) : Threshold n q (q^n * (q-1)) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  intro A D v h
  apply (support_bound hq (exponent_zero _) D v h).trans
  apply Nat.mul_le_mul_right
  simpa [ZMod.card] using card_le_univ (D.image v)

theorem block_carry {A : Type} [DecidableEq A] {q p : ℕ} (hq : 0 < q)
    (F : Finset (Finset A)) (hd : (F : Set (Finset A)).PairwiseDisjoint id)
    (v : A → ℕ) (hv : ∀ T ∈ F, q ∣ ∑ i ∈ T, v i) :
    (q*p ∣ ∑ i ∈ F.biUnion id, v i) ↔ p ∣ ∑ T ∈ F, (∑ i ∈ T, v i) / q := by
  rw [sum_biUnion hd, ← Nat.mul_dvd_mul_iff_left hq (b := p), mul_sum]
  simp only [id]
  rw [sum_congr rfl (fun T hT => Nat.mul_div_cancel' (hv T hT))]

theorem lift_threshold {n q p a b : ℕ} (hq : 0 < q) (hp : 0 < p)
    (small : Threshold n q a) (next : Threshold n p b) :
    Threshold n (q*p) (a+b*q) := by
  classical
  let : NeZero (q*p) := ⟨(Nat.mul_pos hq hp).ne'⟩
  intro A D v hf
  let u := fun i j => ((v i j).val : ZMod q)
  let R := fun T : Finset A => T.card = q ∧ (∑ i ∈ T, u i) = 0
  have step (S : Finset A) (_ : S ⊆ D) (hn : a < S.card) :
      ∃ T, R T ∧ T ⊆ S ∧ T.Nonempty ∧ T.card ≤ q := by
    by_contra h
    apply hn.not_ge (small A S u ?_)
    intro T ht hc he
    exact h ⟨T, ⟨hc,he⟩, ht, card_pos.mp (by omega), hc.le⟩
  obtain ⟨F, hr, hd, hc⟩ := peel D R id a q step
  let w := fun T : Finset A => fun j => (↑((∑ i ∈ T, (v i j).val) / q) : ZMod p)
  apply hc.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply next _ F w
  intro H hh he hz
  have dis : (H : Set (Finset A)).PairwiseDisjoint id :=
    fun _ hx _ hy hne => hd (hh hx) (hh hy) hne
  apply hf (H.biUnion id)
  · exact biUnion_subset.mpr fun T hT => (hr T (hh hT)).2
  · rw [card_biUnion dis]
    simp only [id]
    rw [sum_const_nat (fun T hT => (hr T (hh hT)).1.1), he, mul_comm]
  funext j
  have hv (T) (hT : T ∈ H) : q ∣ ∑ i ∈ T, (v i j).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simpa only [Finset.sum_apply, Pi.zero_apply, u] using congrFun (hr T (hh hT)).1.2 j
  have he' : p ∣ ∑ T ∈ H, (∑ i ∈ T, (v i j).val) / q := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simpa only [Finset.sum_apply, Pi.zero_apply, w] using congrFun hz j
  have e := (block_carry hq H dis (fun i => (v i j).val) hv).mpr he'
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at e
  simpa only [Finset.sum_apply, ZMod.natCast_zmod_val, Pi.zero_apply] using e

theorem iterated_threshold (n p r : ℕ) (hp : 0 < p) {B : ℕ} (h : Threshold n p B) :
    Threshold n (p^r) ((∑ i ∈ range r, p^i)*B) := by
  induction r with
  | zero => simpa using counting_threshold n 1 (by decide)
  | succ r ih =>
    rw [pow_succ, sum_range_succ, add_mul, mul_comm (p^r) B]
    exact lift_threshold (pow_pos hp _) hp ih h

theorem binary_threshold (n r : ℕ) : Threshold n (2^r) (2^n * (2^r-1)) := by
  have e : (∑ i ∈ range r, 2^i) = 2^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have : 0 < 2^r := by positivity
      rw [sum_range_succ, pow_succ, ih]
      omega
  simpa [e, mul_comm] using iterated_threshold n 2 r (by decide) (counting_threshold n 2 (by decide))


/-- An arbitrary prescribed weight list has a universal finite threshold precisely
when its sum vanishes. The embedding selects different sequence positions. -/
theorem prescribed_iff {I : Type} [Fintype I] [Nonempty I] (n q : ℕ) [NeZero q]
    (w : I → ZMod q) :
    (∑ i, w i) = 0 ↔ ∀ (A : Type) (D : Finset A) (v : A → Fin (n+1) → ZMod q),
      q^(n+1) * (Fintype.card I-1) < D.card →
      ∃ f : I ↪ A, (∀ i, f i ∈ D) ∧ (∑ i, w i • v (f i)) = 0 := by
  classical
  constructor
  · intro hw A D v h
    have high : ∃ x, Fintype.card I ≤ (D.filter (fun a => v a = x)).card := by
      by_contra! hn
      apply h.not_ge
      rw [card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _)]
      have hc : (univ : Finset (Fin (n+1) → ZMod q)).card = q^(n+1) := by simp [ZMod.card]
      rw [← hc, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun x _ => Nat.le_sub_one_of_lt (hn x))
    obtain ⟨x,hx⟩ := high
    let T := D.filter fun a => v a = x
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card I ≤ Fintype.card ↥T by rwa [Fintype.card_coe])
    let f : I ↪ A := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    refine ⟨f, fun i => (mem_filter.mp (e i).property).1, ?_⟩
    have eq (i) : v (f i) = x := (mem_filter.mp (e i).property).2
    simp only [eq, ← sum_smul, hw, zero_smul]
  intro h
  let m := q^(n+1) * (Fintype.card I-1)
  obtain ⟨_,_,he⟩ := h (Fin (m+1)) univ (fun _ _ => 1) (by simp [m])
  simpa [Finset.sum_apply] using congrFun he 0

theorem rainbow_units {I : Type} [Fintype I] {R : Type} [CommRing R] [Fintype R]
    (n m : ℕ) (D : Option (Option I) → Finset (Fin n → R))
    (w : Option (Option I) → R) (hw : ∀ i, IsUnit (w i)) (b : Fin n → R)
    (hn : ∀ i, m ≤ (D i).card)
    (hp : Fintype.card R ^ n + 2*m ≤ (D none).card + (D (some none)).card + 1) :
    ∃ F : Finset (Option (Option I) → Fin n → R), F.card = m ∧
      (∀ x ∈ F, (∀ i, x i ∈ D i) ∧ ∑ i, w i • x i = b) ∧
      ∀ i, Set.InjOn (fun x : Option (Option I) → Fin n → R => x i) F := by
  classical
  exact rainbow m D (fun i x => w i • x) b (fun i _ _ _ _ e =>
    (hw i).smul_left_cancel.mp e) hn (by simpa)


theorem threshold_lower (n q b : ℕ) (hq : 1 < q) (h : Threshold n q b) :
    2^n*(q-1) ≤ b := by
  let A := (Fin n → Bool) × Fin (q-1)
  have e : Fintype.card A = 2^n*(q-1) := by simp [A]
  rw [← e, ← card_univ]
  apply h _ _ (fun x => bitVector q x.1)
  intro T _ hc hz
  exact (binary_lower (Fin n) hq T (card_pos.mp (by omega)) hc.le hz).1.ne hc

theorem sharp_binary (n r b : ℕ) (hr : 0 < r) :
    Threshold n (2^r) b ↔ 2^n * (2^r-1) ≤ b := by
  refine ⟨threshold_lower _ _ _ (one_lt_pow₀ (by decide) hr.ne'), ?_⟩
  exact fun h A D v e => (binary_threshold n r A D v e).trans h

/-- Appending fewer than q zero terms converts a short-sum obstruction into an exact one. -/
theorem padded_free {A G : Type*} [AddCommGroup G] {q : ℕ} (hq : 0 < q)
    (D : Finset A) (v : A → G)
    (h : ∀ T ⊆ D, T.Nonempty → T.card ≤ q → ∑ i ∈ T, v i ≠ 0) :
    FreeOf q (D.disjSum (univ : Finset (Fin (q-1)))) (Sum.elim v (fun _ => 0)) := by
  intro T ht hc he
  have sub := toLeft_subset_toLeft ht
  rw [toLeft_disjSum] at sub
  have hr := card_le_univ T.toRight
  rw [Fintype.card_fin] at hr
  have hs : T.toLeft.card + T.toRight.card = T.card := card_toLeft_add_card_toRight
  apply h _ sub (card_pos.mp (by omega)) (by omega)
  rw [← toLeft_disjSum_toRight (u := T), sum_disjSum] at he
  simpa using he

theorem short_threshold {n q b : ℕ} (hq : 0 < q) (hb : Threshold n q b)
    {A : Type} (D : Finset A) (v : A → Fin n → ZMod q)
    (h : ∀ T ⊆ D, T.Nonempty → T.card ≤ q → ∑ i ∈ T, v i ≠ 0) :
    D.card + (q-1) ≤ b := by
  simpa using hb _ _ _ (padded_free hq D v h)

theorem odd_short {p r n : ℕ} [hp : Fact p.Prime] (ho : Odd (p^r))
    {A : Type} (D : Finset A) (v : A → Fin n → ZMod (p^r)) {x B : ℚ}
    (hr : Rate (p^r) 3 x B)
    (hn : B^n * ↑(2*loss (p^r)+1 : ℕ) * ↑(p^r-1 : ℕ) < (D.card + (p^r-1 : ℕ) : ℚ)) :
    ∃ T ⊆ D, T.Nonempty ∧ T.card ≤ p^r ∧ ∑ i ∈ T, v i = 0 := by
  by_contra! h
  have f := padded_free (pow_pos hp.out.pos r) D v h
  obtain ⟨T,ht,hc,he⟩ := odd_egz ho (D.disjSum (univ : Finset (Fin (p^r-1))))
    (Sum.elim v (fun _ => 0)) hr (by simpa using hn)
  exact f T ht hc he

end ZeroSumSliceRank
