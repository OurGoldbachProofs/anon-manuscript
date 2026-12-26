import AllGenusPrimeTwist.RootFamily
import AllGenusPrimeTwist.Greedy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Nested triples, the two-adic seed, and separated auxiliary primes. -/
namespace AllGenusPrimeTwist.Family
open Finset
abbrev F := ZMod 2

def depth (g p : ℕ) := if p = 2 then 8*g + 8 else 2*g + 2

def template (g l i p : ℕ) : ℕ :=
  if p = l then if i = 1 then l else i
  else if i = 0 then 0
  else if p = 2 then (if Odd i then 1 else 4) * 2 ^ (8*(g - ((i+1)/2)))
  else (if Odd i then 1 else 2) * p ^ (2*(g - ((i+1)/2)))

def places (g l : ℕ) := insert l ((range (2*g+2)).filter Nat.Prime)

theorem roots (g l : ℕ) (hl : l.Prime) :
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < 2*g+1 → f i < f j) ∧
      (∀ i < 2*g+1, ∀ p ∈ places g l,
        f i ≡ template g l i p [MOD p ^ depth g p]) ∧
      Roots.Sparse (places g l) (2*g+1) f := by
  apply Roots.construct
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact hl
    exact (mem_filter.mp h).2
  intro p hp h
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)

theorem marked (g l : ℕ) (hg : 1 ≤ g) (hl : l.Prime) (big : 2*g+1 < l)
    (f : ℕ → ℕ) (ht : ∀ i < 2*g+1, ∀ p ∈ places g l,
        f i ≡ template g l i p [MOD p ^ depth g p]) :
    f 0 ≡ f 1 [MOD l] ∧ ¬ f 0 ≡ f 1 [MOD l^2] := by
  have h2 : l ≠ 2 := by omega
  have h (i : ℕ) (hi : i < 2*g+1) : f i ≡ (if i = 1 then l else i) [MOD l^2] := by
    have e := ht i hi l (mem_insert_self _ _)
    simp [template, depth, h2] at e
    exact e.of_dvd (pow_dvd_pow l (by omega))
  have ha : f 0 ≡ 0 [MOD l^2] := by simpa using h 0 (by omega)
  have hb : f 1 ≡ l [MOD l^2] := by simpa using h 1 (by omega)
  have hd : l ∣ l^2 := dvd_pow_self _ (by decide)
  have hz : l ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  refine ⟨(ha.of_dvd hd).trans ((hb.of_dvd hd).trans hz).symm,fun he => ?_⟩
  have hv := Nat.modEq_zero_iff_dvd.mp ((hb.symm.trans he.symm).trans ha)
  have hle := Nat.le_of_dvd hl.pos hv
  nlinarith [hl.two_le]

/-- Seed coordinates are the first two signs, the first two 5-bits, then
the two valuations. The real plane is the line with first sign zero. -/
abbrev Six := Fin 6 → F

def seed (v : Six) : Prop :=
  ∃ a b c : F, v = ![a,0,c,b,0,0]

theorem transverse (v : Six) (h : seed v)
    (hr : v 0 = 0) (hu : v 2 = 0) (hv : v 3 = 0) : v = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h
  simp at hr hu hv
  ext i
  fin_cases i <;> simp [hr,hu,hv]

theorem all_blocks {g : ℕ} (v : Fin g → Six) (h : ∀ i, seed (v i))
    (hr : ∀ i, v i 0 = 0) (hu : ∀ i, v i 2 = 0) (hv : ∀ i, v i 3 = 0) :
    v = 0 := funext fun i => transverse (v i) (h i) (hr i) (hu i) (hv i)

/-- Separated ramified twists. Each new prime is one modulo all earlier
primes and the prescribed base modulus. -/
theorem padding (M B k : ℕ) (hm : M ≠ 0) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, Nat.Prime p ∧ B < p ∧ p ≡ 1 [MOD M]) ∧
      ∀ p ∈ S, ∀ q ∈ S, p < q → q ≡ 1 [MOD p] := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hh,hc⟩ := ih
    let D := M * ∏ p ∈ S, p
    have hd : D ≠ 0 := mul_ne_zero hm (prod_ne_zero_iff.mpr (fun p hp => (hh p hp).1.ne_zero))
    obtain ⟨q,hq,hb,he⟩ := Nat.exists_prime_gt_modEq_one (max B (S.sup id)) hd
    have gt (i : ℕ) (hi : i ∈ S) : i < q :=
      lt_of_le_of_lt (le_sup (f := id) hi) (lt_of_le_of_lt (le_max_right _ _) hb)
    have nq : q ∉ S := fun h => (gt q h).false
    refine ⟨insert q S,by rw [card_insert_of_notMem nq,hs],?_,?_⟩
    · intro p h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨hq, (le_max_left _ _).trans_lt hb, he.of_dvd (dvd_mul_right _ _)⟩
      exact hh p h
    intro i hi j hj hij
    rcases mem_insert.mp hj with rfl | h
    · have hiS := (mem_insert.mp hi).resolve_left hij.ne
      exact he.of_dvd ((dvd_prod_of_mem id hiS).trans (dvd_mul_left _ _))
    rcases mem_insert.mp hi with rfl | h'
    · exact False.elim ((gt j h).not_ge hij.le)
    exact hc i h' j h hij

theorem extra_count (S T : Finset ℕ) (h : Disjoint S T) (k : ℕ) (hk : T.card = k) :
    (S ∪ T).card = S.card + k := by rw [card_union_of_disjoint h,hk]

end AllGenusPrimeTwist.Family
