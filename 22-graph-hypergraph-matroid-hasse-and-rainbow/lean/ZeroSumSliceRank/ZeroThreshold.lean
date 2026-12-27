module
public import ZeroSumSliceRank.OddShortSums
public import ZeroSumSliceRank.TensorPowers

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {A G : Type*} [AddCommGroup G] [DecidableEq G]

def triple (G : Type*) [AddCommGroup G] : Fin 3 → G → G :=
  ![id, id, fun x => -(x+x)]

def APFree (T : Finset G) : Prop := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a+b = c+c → a = c

omit [DecidableEq G] in
theorem ap_induced (D : Finset G) (h : APFree D) :
    Induced D (fun x : Fin 3 → G => (∑ i, triple G i (x i)) = 0) := by
  intro x hx
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change x 0 + (x 1 + -(x 2+x 2)) = 0 ↔ _
  rw [← add_assoc, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro e
    have ha := h _ (hx 0) _ (hx 1) _ (hx 2) e
    have hb := h _ (hx 1) _ (hx 0) _ (hx 2) ((add_comm ..).trans e)
    have hh (i : Fin 3) : x i = x 2 := by fin_cases i <;> first | exact ha | exact hb | rfl
    exact fun i j => (hh i).trans (hh j).symm
  intro he
  rw [he 0 2, he 1 2]

def loss (q : ℕ) : ℕ := if q = 3 then 0 else q-2

theorem free_to_cap {q : ℕ} (ho : Odd q) (exp : ∀ x : G, q • x = 0)
    (D : Finset A) (a : A → G) (h : FreeOf q D a) :
    ∃ T ⊆ D.image a, APFree T ∧ D.card ≤ T.card * (2*loss q+1) * (q-1) := by
  let S := D.image a
  let v := fun c => S.filter fun x => x ≠ c ∧ c+c-x ∈ S
  obtain ⟨m, rfl⟩ := ho
  have b (c : G) (hc : c ∈ S) : (v c).card ≤ loss (2*m+1) := by
    have hn : (v c).card < 2*m := no_large_center m exp S (support_free D a h) c hc
    unfold loss
    split
    · next he =>
        by_contra! hp
        obtain ⟨x, hx⟩ := card_pos.mp hp
        obtain ⟨hx', hxc, hy⟩ := mem_filter.mp hx
        have hxy : x ≠ c+c-x := fun e => hxc (no_double exp x c (by nth_rw 1 [e]; abel))
        have hy' : c+c-x ∈ v c := mem_filter.mpr ⟨hy, by
          intro e
          exact hxc (by rw [← sub_sub_cancel (c+c) x, e]; abel), by rwa [sub_sub_cancel]⟩
        have := one_lt_card.mpr ⟨x,hx,_,hy',hxy⟩
        omega
    omega
  obtain ⟨T, ht, hv, hn⟩ := thin_out S v _ b
  refine ⟨T, ht, ?_, (support_bound (by omega) exp D a h).trans (Nat.mul_le_mul_right _ hn)⟩
  intro x hx y hy c hc e
  by_contra hxc
  apply hv c hc x hx (Ne.symm hxc)
  exact mem_filter.mpr ⟨ht hx, hxc, by rw [← e, add_sub_cancel_left]; exact ht hy⟩

theorem odd_egz {p r n : ℕ} [Fact p.Prime] (ho : Odd (p^r))
    (D : Finset A) (a : A → Fin n → ZMod (p^r)) {x B : ℚ} (hr : Rate (p^r) 3 x B)
    (hn : B^n * ↑(2*loss (p^r)+1 : ℕ) * ↑(p^r-1 : ℕ) < (D.card : ℚ)) :
    ∃ T ⊆ D, T.card = p^r ∧ ∑ i ∈ T, a i = 0 := by
  by_contra! h
  obtain ⟨T, _, hf, ht⟩ := free_to_cap ho (exponent_zero _) D a h
  have hc := cyclic_power (p := p) r (I := Fin 3) (by simp) T (triple _) 0
    (ap_induced T hf) (by simpa using hr : Rate (p^r) (Fintype.card (Fin 3)) x B)
  apply hn.not_ge
  exact le_trans (by exact_mod_cast ht :
    (D.card : ℚ) ≤ (T.card : ℚ) * ↑(2*loss (p^r)+1 : ℕ) * ↑(p^r-1 : ℕ))
    (by gcongr)

end ZeroSumSliceRank
