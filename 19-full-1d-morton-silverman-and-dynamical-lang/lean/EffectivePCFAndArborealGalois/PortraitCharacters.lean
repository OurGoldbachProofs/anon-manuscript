import Mathlib
import EffectivePCFAndArborealGalois.BinaryPortraits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.PortraitCharacters

export EffectivePCFAndArborealGalois.BinaryPortraits (Fork W wreath order mul_flip mul_part)

variable {G : Type} [Group G]

def leftSection : G →* Fork G where
  toFun g := ⟨1, fun i => if i = 1 then g else 1⟩
  map_one' := by refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_; funext i; simp; rfl
  map_mul' g h := by
    refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext (one_mul _).symm ?_
    funext i
    change (if i = 1 then g*h else 1) =
      (if 1*i = 1 then g else 1)*(if i = 1 then h else 1)
    by_cases hi : i = 1 <;> simp [hi]

def switch (G : Type) [Group G] : Fork G := ⟨-1, fun _ => 1⟩

theorem section_factor (χ : Fork G →* ℤˣ) (w : Fork G) :
    χ w = (if χ (switch G) = 1 then 1 else w.flip) *
      (χ (leftSection (w.part 1)) * χ (leftSection (w.part (-1)))) := by
  let swap : ℤˣ → Fork G := fun a => ⟨a, fun _ => 1⟩
  have fact : w = swap w.flip * (leftSection (w.part 1) *
      (switch G * leftSection (w.part (-1)) * switch G)) := by
    apply EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext
    · simp [mul_flip, swap, leftSection, switch]
    · funext i
      rcases Int.units_eq_one_or i with rfl | rfl <;>
        simp [mul_part, mul_flip, swap, leftSection, switch]
  have root : χ (swap w.flip) = if χ (switch G) = 1 then 1 else w.flip := by
    rcases Int.units_eq_one_or w.flip with h | h
    · rw [h, show swap 1 = 1 from rfl, map_one]; simp
    · rw [h, show swap (-1) = switch G from rfl]
      rcases Int.units_eq_one_or (χ (switch G)) with ht | ht <;> simp [ht]
  conv_lhs => rw [fact]
  rw [map_mul, root, map_mul, map_mul, map_mul]
  rw [mul_right_comm (χ (switch G)), Int.units_mul_self, one_mul]

/-- Index zero records the permutation at the root. -/
def parity : (n : ℕ) → ℕ → W n → ℤˣ
  | 0, _, _ => 1
  | n+1, 0, w => (wreath n w).flip
  | n+1, j+1, w =>
    parity n j ((wreath n w).part 1) * parity n j ((wreath n w).part (-1))

theorem parity_one (n j : ℕ) : parity n j 1 = 1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change parity n j 1 * parity n j 1 = 1
      rw [ih, one_mul]

theorem expansion (n : ℕ) (χ : W n →* ℤˣ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ ∀ w, χ w = ∏ j ∈ s, parity n j w := by
  induction n with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, fun w => ?_⟩
    rw [Finset.prod_empty, show w = 1 from Subsingleton.elim (α := Unit) _ _, map_one]
  | succ n ih =>
    let φ := χ.comp (wreath n).symm.toMonoidHom
    obtain ⟨s, hs, he⟩ := ih (φ.comp leftSection)
    let t := s.image Nat.succ
    have ht : t ⊆ Finset.range (n+1) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (hs hj)))
    have eq (w : W (n+1)) :
        χ w = (if φ (switch (W n)) = 1 then 1 else (wreath n w).flip) *
          ∏ j ∈ t, parity (n+1) j w := by
      have hf := section_factor φ (wreath n w)
      have hv (u : W n) : φ (leftSection u) = ∏ j ∈ s, parity n j u := he u
      rw [hv, hv, ← Finset.prod_mul_distrib] at hf
      unfold t
      rw [Finset.prod_image (fun _ _ _ _ h => Nat.succ.inj h)]
      exact hf
    by_cases ha : φ (switch (W n)) = 1
    · exact ⟨t, ht, fun w => by simpa [ha] using eq w⟩
    · refine ⟨insert 0 t, Finset.insert_subset (by simp) ht, fun w => ?_⟩
      rw [Finset.prod_insert (by simp [t]), eq w, ite_eq_right ha]
      rfl

theorem single_flip (n j : ℕ) (hj : j < n) :
    ∃ w : W n, ∀ k, parity n k w = if k = j then -1 else 1 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      refine ⟨(wreath n).symm (switch (W n)), fun k => ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
        change parity n k 1 * parity n k 1 = _
        simp [parity_one]
    | succ j =>
      obtain ⟨w, hw⟩ := ih j (by omega)
      refine ⟨(wreath n).symm (leftSection w), fun k => ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
        rw [parity, MulEquiv.apply_symm_apply]
        simp [leftSection, parity_one, hw]

theorem detects_proper (n : ℕ) (ρ : G →* W n) (h : ¬Function.Surjective ρ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.Nonempty ∧
      ∀ g, ∏ j ∈ s, parity n j (ρ g) = 1 := by
  have hp : IsPGroup 2 (W n) := IsPGroup.of_card (order n)
  have : Group.IsNilpotent (W n) := hp.isNilpotent
  obtain ⟨M, hm, inc⟩ := (eq_top_or_exists_le_coatom ρ.range).resolve_left
    (mt MonoidHom.range_eq_top.mp h)
  have hi := hp.isCoatom_iff_index_eq_prime.mp hm
  have : M.Normal := Subgroup.normal_of_index_eq_two hi
  let e : (W n ⧸ M) ≃* ℤˣ := mulEquivOfPrimeCardEq ((M.index_eq_card).symm.trans hi)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have ker (w : W n) : χ w = 1 ↔ w ∈ M := by
    change e (QuotientGroup.mk' M w) = 1 ↔ _
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff w
  obtain ⟨s, hs, eq⟩ := expansion n χ
  refine ⟨s, hs, ?_, fun g => (eq _).symm.trans ((ker _).mpr (inc ⟨g, rfl⟩))⟩
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  exact hm.1 (eq_top_iff.mpr fun w _ => (ker _).mp (by simp [eq, he]))

end EffectivePCFAndArborealGalois.PortraitCharacters

#print axioms EffectivePCFAndArborealGalois.PortraitCharacters.section_factor
#print axioms EffectivePCFAndArborealGalois.PortraitCharacters.parity_one
#print axioms EffectivePCFAndArborealGalois.PortraitCharacters.expansion
#print axioms EffectivePCFAndArborealGalois.PortraitCharacters.single_flip
#print axioms EffectivePCFAndArborealGalois.PortraitCharacters.detects_proper
