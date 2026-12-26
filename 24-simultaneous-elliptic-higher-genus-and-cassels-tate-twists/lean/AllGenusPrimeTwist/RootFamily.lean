import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! A CRT construction. The template at every small prime and at an extra
marked prime can be specified independently of the order of the real roots. -/
namespace AllGenusPrimeTwist.Roots
open Finset

theorem largeCRT (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (d a : ℕ → ℕ) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ p ∈ S, x ≡ a p [MOD p ^ d p] := by
  let f (p : ℕ) := p ^ d p
  have pos : ∀ p ∈ S, f p ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have cp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro p hp q hq hn
    exact Nat.coprime_pow_primes _ _ (hS p hp) (hS q hq) hn
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a f S pos cp
  let M := ∏ p ∈ S, f p
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr pos
  refine ⟨t + M*(B+1), ?_, fun p hp => ?_⟩
  · have hb := Nat.mul_le_mul_right (B+1) (show 1 ≤ M by omega)
    omega
  have hd : f p ∣ M := dvd_prod_of_mem f hp
  have e := (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_right M (B+1)))).add_left t
  rw [add_zero] at e
  exact e.trans (ht p hp)

theorem avoid (n p : ℕ) (f : ℕ → ℕ) (h : n < p) :
    ∃ a, ∀ i < n, ¬ a ≡ f i [MOD p] := by
  have lt : ((range n).image (fun i => f i % p)).card < (range p).card :=
    lt_of_le_of_lt card_image_le (by simpa)
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨a, fun i hi he => hn (mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩)⟩
  exact (show f i % p = a % p from he.symm).trans (Nat.mod_eq_of_lt (mem_range.mp ha))

def Sparse (S : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∉ S → ∀ i j k l, i < j → j < l → k < l → l < n →
    f i ≡ f j [MOD p] → ¬ f k ≡ f l [MOD p]

theorem construct (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (d : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (n : ℕ) (small : ∀ p, Nat.Prime p → p ≤ n → p ∈ S) :
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < n → f i < f j) ∧
      (∀ i < n, ∀ p ∈ S, f i ≡ a i p [MOD p^d p]) ∧ Sparse S n f := by
  classical
  induction n with
  | zero => exact ⟨0,by simp,by simp,by simp [Sparse]⟩
  | succ n ih =>
    obtain ⟨f,hf,ht,hs⟩ := ih (fun p hp h => small p hp (by omega))
    let B := (range n).sup f
    have bound (i : ℕ) (hi : i < n) : f i ≤ B := le_sup (f := f) (mem_range.mpr hi)
    let R := (range (B+1)).filter fun p => Nat.Prime p ∧ p ∉ S ∧
      ∃ i j, i < j ∧ j < n ∧ f i ≡ f j [MOD p]
    have extra (p : ℕ) : ∃ t, p ∈ R → ∀ i < n, ¬ t ≡ f i [MOD p] := by
      by_cases h : p ∈ R
      · obtain ⟨hp,hn,_⟩ := (mem_filter.mp h).2
        obtain ⟨t,ht'⟩ := avoid n p f (by
          have := mt (small p hp) hn
          omega)
        exact ⟨t,fun _ => ht'⟩
      exact ⟨0,by simp [h]⟩
    choose b hb using extra
    have primes (p : ℕ) (hp : p ∈ S ∪ R) : Nat.Prime p := by
      rcases mem_union.mp hp with h | h
      · exact hS _ h
      exact (mem_filter.mp h).2.1
    obtain ⟨x,hx,hcon⟩ := largeCRT (S∪R) primes (fun p => if p ∈ S then d p else 1)
      (fun p => if p ∈ S then a n p else b p) B
    let g := fun i => if i = n then x else f i
    have old (i : ℕ) (h : i < n) : g i = f i := ite_eq_right (by omega)
    have last : g n = x := ite_eq_left rfl
    refine ⟨g,?_,?_,?_⟩
    · intro i j hij hj
      rw [old i (by omega)]
      by_cases e : j = n
      · subst j
        rw [last]
        exact (bound i hij).trans_lt hx
      rw [old j (by omega)]
      exact hf _ _ hij (by omega)
    · intro i hi p hp
      by_cases e : i = n
      · subst i
        rw [last]
        simpa [hp] using hcon p (mem_union_left _ hp)
      rw [old i (by omega)]
      exact ht i (by omega) p hp
    intro p hp hn i j k l hij hj hk hl he
    rw [old i (by omega),old j (by omega)] at he
    rw [old k (by omega)]
    by_cases e : l = n
    · subst l
      rw [last]
      have le : p ≤ B := by
        by_contra! gt
        have eq : f i % p = f j % p := he
        rw [Nat.mod_eq_of_lt ((bound i (by omega)).trans_lt gt),
          Nat.mod_eq_of_lt ((bound j hj).trans_lt gt)] at eq
        exact (hf i j hij hj).ne eq
      have hR : p ∈ R := mem_filter.mpr
        ⟨mem_range.mpr (by omega),hp,hn,i,j,hij,hj,he⟩
      have hc : x ≡ b p [MOD p] := by
        simpa [hn] using hcon p (mem_union_right _ hR)
      exact fun h => hb p hR k hk (hc.symm.trans h.symm)
    rw [old l (by omega)]
    exact hs p hp hn i j k l hij hj hk (by omega) he

theorem unique_pair (S : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) (h : Sparse S n f)
    (p : ℕ) (hp : Nat.Prime p) (hn : p ∉ S)
    (i j k l : ℕ) (hij : i < j) (hj : j < n) (hkl : k < l) (hl : l < n)
    (he : f i ≡ f j [MOD p]) (he' : f k ≡ f l [MOD p]) : i = k ∧ j = l := by
  rcases lt_trichotomy j l with hlt | rfl | hlt
  · exact False.elim (h p hp hn i j k l hij hlt hkl hl he he')
  · refine ⟨?_,rfl⟩
    rcases lt_trichotomy i k with hlt | rfl | hlt
    · exact False.elim (h p hp hn i k k j hlt hkl hkl hj (he.trans he'.symm) he')
    · rfl
    exact False.elim (h p hp hn k i i j hlt hij hij hj (he'.trans he.symm) he)
  exact False.elim (h p hp hn k l i j hkl hlt hij hj he' he)

end AllGenusPrimeTwist.Roots
