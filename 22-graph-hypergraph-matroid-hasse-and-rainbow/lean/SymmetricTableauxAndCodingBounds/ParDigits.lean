module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Glaisher


open Finset Nat.Partition

variable {d n : ℕ}

def digit (d c e : ℕ) := c / d^e % d

def readDigits (d n : ℕ) (f : ℕ → ℕ) := ∑ e ∈ range n, f e * d^e

lemma read_succ (d n : ℕ) (f : ℕ → ℕ) :
    readDigits d (n+1) f = f 0 + d * readDigits d n (fun e => f (e+1)) := by
  rw [readDigits,readDigits,sum_range_succ',Finset.mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring

lemma digit_succ (d c e : ℕ) : digit d c (e+1) = digit d (c/d) e := by
  rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]

lemma read_digit (hd : 1 < d) {c : ℕ} (h : c < d^n) :
    readDigits d n (digit d c) = c := by
  induction n generalizing c with
  | zero => simp [readDigits,show c = 0 by simpa using h]
  | succ n ih =>
    have hc : c / d < d^n := by
      rw [Nat.div_lt_iff_lt_mul (by omega),← pow_succ]
      exact h
    rw [read_succ,show (fun e => digit d c (e+1)) = digit d (c/d) by
        funext e; exact digit_succ _ _ _,ih hc]
    simpa [digit] using Nat.mod_add_div c d

lemma digit_read (hd : 1 < d) {f : ℕ → ℕ} (h : ∀ e, f e < d)
    {e : ℕ} (he : e < n) : digit d (readDigits d n f) e = f e := by
  induction n generalizing e f with
  | zero => omega
  | succ n ih =>
    rw [read_succ]
    cases e with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ e =>
      rw [digit_succ, Nat.add_mul_div_left _ _ (show 0 < d by omega),
        Nat.div_eq_of_lt (h 0),zero_add]
      exact ih (fun e => h (e+1)) (by omega)

def bases (d n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun b => ¬ d ∣ b)

def points (d n : ℕ) := bases d n ×ˢ range n

def value (d : ℕ) (p : ℕ × ℕ) := d^p.2 * p.1

lemma mem_bases {b : ℕ} : b ∈ bases d n ↔ (1 ≤ b ∧ b ≤ n) ∧ ¬ d ∣ b := by
  simp [bases]

lemma covers (hd : 1 < d) {a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    a ∈ (points d n).image (value d) := by
  obtain ⟨e,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' d hd.ne'
  have hb' := Nat.le_of_dvd ha (show b ∣ a by rw [he]; exact dvd_mul_left _ _)
  have he' := Nat.le_of_dvd ha (show d^e ∣ a by rw [he]; exact dvd_mul_right _ _)
  have hle : e < n := (Nat.lt_pow_self hd).trans_le (he'.trans han)
  have hpos : 0 < b := Nat.pos_of_ne_zero fun h => hb (h.symm ▸ dvd_zero d)
  exact mem_image.mpr ⟨(b,e), mem_product.mpr ⟨mem_bases.mpr ⟨⟨hpos,hb'.trans han⟩,hb⟩,
    mem_range.mpr hle⟩,he.symm⟩

lemma value_pos (hd : 1 < d) {p : ℕ × ℕ} (hp : p ∈ points d n) : 0 < value d p :=
  Nat.mul_pos (pow_pos (by omega) _) (mem_bases.mp (mem_product.mp hp).1).1.1

lemma level_le (hd : 1 < d) {a b i j : ℕ}
    (hb : ¬ d ∣ b) (h : d^i * a = d^j * b) : i ≤ j := by
  by_contra! he
  have hdiv := (Nat.pow_dvd_pow d he).trans (dvd_mul_right (d^i) a)
  rw [h,pow_succ] at hdiv
  obtain ⟨c,hc⟩ := hdiv
  rw [mul_assoc] at hc
  exact hb ⟨c,Nat.mul_left_cancel (pow_pos (by omega) j) hc⟩

lemma index_injective (hd : 1 < d) : Set.InjOn (value d) (points d n) := by
  rintro ⟨a,i⟩ h₁ ⟨b,j⟩ h₂ he
  change d^i * a = d^j * b at he
  have h₃ := level_le hd (mem_bases.mp (mem_product.mp h₂).1).2 he
  have h₄ := level_le hd (mem_bases.mp (mem_product.mp h₁).1).2 he.symm
  obtain rfl := h₃.antisymm h₄
  rw [Nat.mul_left_cancel (pow_pos (show 0 < d by omega) i) he]

variable {ι : Type}

def parts (s : Finset ι) (v f : ι → ℕ) :=
  ∑ i ∈ s, Multiset.replicate (f i) (v i)

lemma parts_sum (s : Finset ι) (v f : ι → ℕ) :
    (parts s v f).sum = ∑ i ∈ s, f i * v i := by
  simp [parts, Multiset.sum_sum,Multiset.sum_replicate]

lemma parts_count {s : Finset ι} {v : ι → ℕ} (h : Set.InjOn v s) (f : ι → ℕ)
    {i : ι} (hi : i ∈ s) : (parts s v f).count (v i) = f i := by
  rw [parts,Multiset.count_sum',sum_eq_single_of_mem i hi]
  · exact Multiset.count_replicate_self _ _
  · intro j hj hne
    exact (Multiset.count_replicate _ _ _).trans (ite_eq_right fun e => hne (h hj hi e))

lemma parts_mem {s : Finset ι} {v f : ι → ℕ} {b : ℕ} (h : b ∈ parts s v f) :
    ∃ i ∈ s, v i = b := by
  by_contra! hn
  have he := Multiset.count_pos.mpr h
  rw [parts,Multiset.count_sum',sum_eq_zero] at he
  · omega
  · exact fun i hi => (Multiset.count_replicate _ _ _).trans (ite_eq_right (hn i hi))

lemma count_weight {s : Finset ℕ} {p : Nat.Partition n} (h : ∀ a ∈ p.parts, a ∈ s) :
    ∑ a ∈ s, p.parts.count a * a = n := by
  refine Eq.trans ?_ p.parts_sum
  rw [sum_multiset_count]
  simp only [smul_eq_mul]
  symm
  refine sum_subset (fun x hx => h x (Multiset.mem_toFinset.mp hx)) ?_
  intro x _ hx
  simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hx)]

lemma count_bound (p : Nat.Partition n) (a : ℕ) : p.parts.count a ≤ n := by
  by_cases h : a ∈ p.parts
  · have he := count_weight (p:=p) (s:=p.parts.toFinset)
      (fun _ h => Multiset.mem_toFinset.mpr h)
    exact (Nat.le_mul_of_pos_right _ (p.parts_pos h)).trans
      ((single_le_sum (fun x _ => Nat.zero_le (p.parts.count x*x))
        (Multiset.mem_toFinset.mpr h)).trans_eq he)
  · simp [Multiset.count_eq_zero_of_notMem h]

end SymmetricTableauxAndCodingBounds.Glaisher
