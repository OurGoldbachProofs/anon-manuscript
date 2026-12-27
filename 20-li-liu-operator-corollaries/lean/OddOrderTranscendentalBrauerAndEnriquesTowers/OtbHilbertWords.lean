import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbHilbertTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Rational square classes by signed prime factorizations. -/

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Hilbert

def word (x : ℚˣ) : List ℕ :=
  (if (x : ℚ) < 0 then [0] else []) ++
    (x : ℚ).num.natAbs.primeFactorsList ++ (x : ℚ).den.primeFactorsList

def value (p : ℕ) : ℚ := if p = 0 then -1 else p

theorem generator_mem (x : ℚˣ) {p : ℕ} (h : p ∈ word x) : Generator p := by
  simp only [word,List.mem_append] at h
  rcases h with (h|h)|h
  · left
    split at h <;> simp_all
  · exact Or.inr (Nat.prime_of_mem_primeFactorsList h)
  · exact Or.inr (Nat.prime_of_mem_primeFactorsList h)

theorem prime_values {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactorsList.map value).prod = (n : ℚ) := by
  have hv : n.primeFactorsList.map value = n.primeFactorsList.map (Nat.cast : ℕ → ℚ) := by
    refine List.map_congr_left fun p hp => ?_
    rw [value, ite_eq_right (Nat.prime_of_mem_primeFactorsList hp).ne_zero]
  rw [hv, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hn]

theorem word_value (x : ℚˣ) :
    ((word x).map value).prod = (x : ℚ) * ((x : ℚ).den : ℚ)^2 := by
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr x.ne_zero)
  rw [word, List.map_append,List.map_append,List.prod_append,List.prod_append,
    prime_values hn,prime_values (Rat.den_ne_zero _),sq,← mul_assoc, Rat.mul_den_eq_num]
  congr 1
  split
  · rename_i h
    have he := Int.natAbs_of_nonneg (neg_nonneg.mpr (Rat.num_neg.mpr h).le)
    rw [Int.natAbs_neg] at he
    have he' := congrArg (Int.cast : ℤ → ℚ) he
    rw [Int.cast_natCast,Int.cast_neg] at he'
    simp [value, he']
  · rename_i h
    simpa using (le_of_not_gt h)

def natPart (f : ℕ → ℤ) (n : ℕ) : ℤ := (n.primeFactorsList.map f).prod

def signPart (f : ℕ → ℤ) (x : ℚˣ) : ℤ := if (x : ℚ) < 0 then f 0 else 1

def evaluate (f : ℕ → ℤ) (x : ℚˣ) : ℤ := ((word x).map f).prod

theorem evaluate_parts (f : ℕ → ℤ) (x : ℚˣ) : evaluate f x = signPart f x *
    (natPart f (x : ℚ).num.natAbs * natPart f (x : ℚ).den) := by
  unfold evaluate word signPart natPart
  split
  · simp
  · simp

theorem natPart_mul (f : ℕ → ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    natPart f (m*n) = natPart f m * natPart f n := by
  unfold natPart
  rw [((Nat.perm_primeFactorsList_mul hm hn).map f).prod_eq, List.map_append, List.prod_append]

theorem list_square {f : ℕ → ℤ} {l : List ℕ} (h : ∀ p ∈ l, f p * f p = 1) :
    (l.map f).prod * (l.map f).prod = 1 := by
  rw [← List.prod_map_mul]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact h p hp

variable {f : ℕ → ℤ}

theorem natPart_sq (hf : ∀ p, Generator p → f p * f p = 1) (n : ℕ) :
    natPart f n * natPart f n = 1 :=
  list_square (fun _ hp => hf _ (Or.inr (Nat.prime_of_mem_primeFactorsList hp)))

theorem signPart_mul (hf : ∀ p, Generator p → f p * f p = 1) (x y : ℚˣ) :
    signPart f (x*y) = signPart f x * signPart f y := by
  unfold signPart
  rw [Units.val_mul]
  rcases lt_or_gt_of_ne x.ne_zero with hx|hx <;> rcases lt_or_gt_of_ne y.ne_zero with hy|hy
  · rw [ite_eq_right (not_lt.mpr (mul_pos_of_neg_of_neg hx hy).le),
      ite_eq_left hx,ite_eq_left hy,hf _ (Or.inl rfl)]
  · rw [ite_eq_left (mul_neg_of_neg_of_pos hx hy),ite_eq_left hx,ite_eq_right hy.not_gt,mul_one]
  · rw [ite_eq_left (mul_neg_of_pos_of_neg hx hy),ite_eq_right hx.not_gt,ite_eq_left hy,one_mul]
  · rw [ite_eq_right (mul_pos hx hy).not_gt,ite_eq_right hx.not_gt,
      ite_eq_right hy.not_gt,one_mul]

theorem clear_square_factors {A B C D E G : ℤ} (h : A * E * G = B * C * D)
    (hd : D * D = 1) (he : E * E = 1) (hg : G * G = 1) :
    A * D = B * E * (C * G) := by
  calc
    A * D = A * D * (E * E) * (G * G) := by rw [he,hg,mul_one,mul_one]
    _ = A * E * G * (D * E * G) := by ring
    _ = B * E * (C * G) * (D * D) := by rw [h]; ring
    _ = _ := by rw [hd,mul_one]

theorem evaluate_mul (hf : ∀ p, Generator p → f p * f p = 1) (x y : ℚˣ) :
    evaluate f (x*y) = evaluate f x * evaluate f y := by
  have hn (z : ℚˣ) : (z : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr z.ne_zero)
  have hh := congrArg Int.natAbs (Rat.mul_num_den' (x : ℚ) y)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
  have h := congrArg (natPart f) hh
  have hd (z : ℚˣ) := Rat.den_ne_zero (z : ℚ)
  change natPart _ ((↑(x*y) : ℚ).num.natAbs * (x : ℚ).den * (y : ℚ).den) =
    natPart _ ((x : ℚ).num.natAbs * (y : ℚ).num.natAbs * (↑(x*y) : ℚ).den) at h
  rw [natPart_mul f (mul_ne_zero (hn _) (hd _)) (hd _),
    natPart_mul f (hn _) (hd _), natPart_mul f (mul_ne_zero (hn _) (hn _)) (hd _),
    natPart_mul f (hn _) (hn _)] at h
  rw [evaluate_parts, evaluate_parts, evaluate_parts, signPart_mul hf,
    clear_square_factors h (natPart_sq hf _) (natPart_sq hf _) (natPart_sq hf _)]
  ring

theorem evaluate_sq (hf : ∀ p, Generator p → f p * f p = 1) (x : ℚˣ) :
    evaluate f x * evaluate f x = 1 :=
  list_square (fun _ hp => hf _ (generator_mem x hp))

end Hilbert
end OddOrderTranscendentalBrauerAndEnriquesTowers
