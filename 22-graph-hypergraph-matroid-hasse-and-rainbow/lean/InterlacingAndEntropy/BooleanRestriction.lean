module
public import InterlacingAndEntropy.WalshNeighbors

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Cube

open Finset Function
open scoped Classical
variable {n d : ℕ}

def embedFace (e : Fin d ↪ Fin n) (x : Q d) : Q n :=
  extend e x (fun _ => false)

theorem embed_injective (e : Fin d ↪ Fin n) : Injective (embedFace e) := by
  intro x y h
  funext i
  simpa [embedFace, e.injective.extend_apply] using congrFun h (e i)

theorem embed_adjacent (e : Fin d ↪ Fin n) {x y : Q d} (h : y ∈ x.adjacent) :
    embedFace e y ∈ (embedFace e x).adjacent := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨e i, by simpa [embedFace, e.injective.extend_apply] using hi, ?_⟩
  intro j hj
  by_cases hex : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hex
    exact congrArg e (hu a (by simpa [embedFace, e.injective.extend_apply] using hj))
  · exact False.elim (hj (by simp [embedFace, extend_apply' _ _ _ hex]))

def sensitivity (b : Q n → Bool) : ℕ :=
  univ.sup fun x : Q n => (x.adjacent ∩ {y | b y ≠ b x}).toFinset.card

/-- Signed Möbius coefficient up to a factor of ±2 for positive d. -/
def difference (b : Q n → Bool) (e : Fin d ↪ Fin n) : ℤ :=
  ∑ x : Q d, walsh univ x * signBit (b (embedFace e x))

def degree (b : Q n → Bool) : ℕ :=
  ((range (n+1)).filter fun d => ∃ e : Fin d ↪ Fin n, difference b e ≠ 0).sup id

theorem majority {m : ℕ} (g : Q (m+1) → ℤ)
    (hu : ∀ x, g x = 1 ∨ g x = -1) (hn : ∑ x, g x ≠ 0) :
    ∃ c : ℤ, 2 ^ m < ({x | g x = c} : Set (Q (m+1))).toFinset.card := by
  have h (x : Q (m+1)) :
      g x = (if g x = 1 then (1:ℤ) else 0) - (if g x = -1 then 1 else 0) := by
    rcases hu x with h | h <;> simp [h]
  have h' := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h'
  have hc := card_filter_add_card_filter_not (s := univ) (fun x => g x = 1)
  have he (x : Q (m+1)) : g x ≠ 1 ↔ g x = -1 := by
    rcases hu x with e | e <;> simp [e]
  simp_rw [he, card_univ, Q.card, pow_succ] at hc
  by_cases h1 : 2 ^ m < #{x | g x = 1}
  · exact ⟨1, by simpa using h1⟩
  · refine ⟨-1, ?_⟩
    have hne : #{x | g x = 1} ≠ #{x | g x = -1} := fun heq => hn (h'.trans (by rw [heq, sub_self]))
    have : 2 ^ m < #{x | g x = -1} := by omega
    simpa using this

theorem restriction_bound (b : Q n → Bool) {m : ℕ} (e : Fin (m+1) ↪ Fin n)
    (h : difference b e ≠ 0) : Real.sqrt (m + 1) ≤ sensitivity b := by
  let g (x : Q (m+1)) := walsh univ x * signBit (b (embedFace e x))
  have hu (x : Q (m+1)) : g x = 1 ∨ g x = -1 := by
    unfold g
    rcases walsh_unit univ x with hx | hx <;>
      cases h' : b (embedFace e x) <;> simp [hx, signBit]
  obtain ⟨c, hc⟩ := majority g hu h
  let S := {x | g x = c}
  obtain ⟨x, hx, hdeg⟩ := huang_degree_theorem S (by simpa [Set.toFinset_card, S, Nat.succ_le_iff] using hc)
  refine hdeg.trans (Nat.cast_le.mpr (le_trans ?_ (Finset.le_sup
    (f := fun z : Q n => (z.adjacent ∩ {y | b y ≠ b z}).toFinset.card)
    (mem_univ (embedFace e x)))))
  apply Finset.card_le_card_of_injOn (embedFace e) _ (embed_injective e).injOn
  intro y hy
  have hy0 : y ∈ S ∩ x.adjacent := by simpa only [Finset.mem_coe, Set.mem_toFinset] using hy
  obtain ⟨hy', ha⟩ := hy0
  refine Set.mem_toFinset.mpr ⟨embed_adjacent e ha, ?_⟩
  intro hxy
  have hyx : g y = g x := Eq.trans hy' (Eq.symm hx)
  have hneg : g y = -g x := by unfold g; rw [adjacent_sign ha, hxy, neg_mul]
  rcases hu x with he | he <;> omega

theorem boolean_sensitivity (b : Q n → Bool) : Real.sqrt (degree b) ≤ sensitivity b := by
  unfold degree
  let S := (range (n+1)).filter fun d => ∃ e : Fin d ↪ Fin n, difference b e ≠ 0
  by_cases hs : S.Nonempty
  · obtain ⟨d, hd, h⟩ := exists_mem_eq_sup S hs id
    rw [h, id_eq]
    obtain ⟨e, he⟩ := (mem_filter.mp hd).2
    cases d with
    | zero => simp
    | succ m => simpa using restriction_bound b e he
  · change Real.sqrt (↑(S.sup id) : ℝ) ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end InterlacingAndEntropy.Cube
