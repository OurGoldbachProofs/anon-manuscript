module
public import ZeroSumSliceRank.SparseNeighbors

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {G A : Type*} [AddCommGroup G] [DecidableEq G]

def FreeOf (q : ℕ) (D : Finset A) (a : A → G) : Prop :=
  ∀ T ⊆ D, T.card = q → ∑ i ∈ T, a i ≠ 0

omit [DecidableEq G] in
theorem no_double {m : ℕ} (h : ∀ a : G, (2*m+1) • a = 0) (x y : G)
    (e : x+x = y+y) : x = y := by
  have hx := h x
  have hy := h y
  rw [succ_nsmul, mul_nsmul, two_nsmul, e] at hx
  rw [succ_nsmul, mul_nsmul, two_nsmul] at hy
  exact add_left_cancel (hx.trans hy.symm)

theorem pair_extract (d : G) (E : Finset G)
    (h : ∀ x ∈ E, d-x ∈ E ∧ x ≠ d-x) (m : ℕ) (hn : 2*m ≤ E.card) :
    ∃ T ⊆ E, T.card = 2*m ∧ ∑ x ∈ T, x = m • d := by
  induction m generalizing E with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < E.card)
    let y := d-x
    obtain ⟨hy, he⟩ := h x hx
    let U := (E.erase x).erase y
    have hy' : y ∈ E.erase x := mem_erase.mpr ⟨he.symm,hy⟩
    have hs : U ⊆ E := (erase_subset ..).trans (erase_subset ..)
    have hv (z : G) (hz : z ∈ U) : d-z ∈ U ∧ z ≠ d-z := by
      obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
      have hzx := (mem_erase.mp hz').1
      refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_,(h z (hs hz)).1⟩⟩, (h z (hs hz)).2⟩
      · exact fun a => hzx (sub_right_injective a)
      intro a
      exact hzy (by unfold y; rw [← a, sub_sub_cancel])
    have cnt : 2*m ≤ U.card := by
      have := card_erase_add_one hx
      have := card_erase_add_one hy'
      unfold U
      omega
    obtain ⟨T, ht, hc, hv'⟩ := ih U hv cnt
    have ny : y ∉ T := fun e => (mem_erase.mp (ht e)).1 rfl
    have nx : x ∉ insert y T := by
      rw [mem_insert]
      exact not_or.mpr ⟨he, fun e => (mem_erase.mp (mem_erase.mp (ht e)).2).1 rfl⟩
    refine ⟨insert x (insert y T), insert_subset hx (insert_subset hy (ht.trans hs)), ?_, ?_⟩
    · rw [card_insert_of_notMem nx, card_insert_of_notMem ny, hc]; omega
    rw [sum_insert nx, sum_insert ny, hv', succ_nsmul]
    unfold y
    abel

theorem no_large_center (m : ℕ) (h : ∀ x : G, (2*m+1) • x = 0)
    (S : Finset G) (hs : FreeOf (2*m+1) S id) (c : G) (hc : c ∈ S) :
    (S.filter fun x => x ≠ c ∧ c+c-x ∈ S).card < 2*m := by
  let E := S.filter fun x => x ≠ c ∧ c+c-x ∈ S
  have hv (x : G) (hx : x ∈ E) : c+c-x ∈ E ∧ x ≠ c+c-x := by
    obtain ⟨hx', he, hy⟩ := mem_filter.mp hx
    refine ⟨mem_filter.mpr ⟨hy, ?_, by rwa [sub_sub_cancel]⟩, ?_⟩
    · intro a
      apply he
      rw [← sub_sub_cancel (c+c) x, a]; abel
    intro a
    exact he (no_double h x c (by nth_rw 1 [a]; abel))
  by_contra! hn
  obtain ⟨T, ht, hT, hz⟩ := pair_extract _ E hv m hn
  have nc : c ∉ T := fun e => (mem_filter.mp (ht e)).2.1 rfl
  apply hs (insert c T) (insert_subset hc (ht.trans (filter_subset ..)))
    (by rw [card_insert_of_notMem nc, hT])
  rw [sum_insert nc]
  simp only [id, hz]
  rw [add_comm]
  have h' := h c
  rw [succ_nsmul, mul_nsmul, two_nsmul] at h'
  exact h'

omit [DecidableEq G] in
theorem exponent_zero (q : ℕ) {N : Type*} (a : N → ZMod q) : q • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_self, zero_smul]

theorem support_bound {q : ℕ} (hq : 0 < q) (exp : ∀ x : G, q • x = 0)
    (D : Finset A) (a : A → G) (h : FreeOf q D a) :
    D.card ≤ (D.image a).card * (q-1) := by
  classical
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo a D (D.image a) from
    fun x hx => mem_image_of_mem a hx)]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  by_contra! hn
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (by omega : q ≤ (D.filter (fun i => a i = x)).card)
  apply h T (ht.trans (filter_subset ..)) hc
  rw [sum_congr rfl (fun i hi => (mem_filter.mp (ht hi)).2), sum_const, hc, exp]

theorem support_free {q : ℕ} (D : Finset A) (a : A → G) (h : FreeOf q D a) :
    FreeOf q (D.image a) id := by
  classical
  intro T ht hc he
  obtain ⟨S, hs, hi, rfl⟩ := extract_distinct D a T ht
  rw [card_image_of_injOn hi] at hc
  rw [sum_image hi] at he
  exact h S hs hc he

end ZeroSumSliceRank
