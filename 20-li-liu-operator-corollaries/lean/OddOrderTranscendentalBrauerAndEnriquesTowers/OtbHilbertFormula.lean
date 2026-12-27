import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbHilbertSymbol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Combining generator signs into valuation and unit formulas. -/

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Hilbert

def weight (f : ℕ → ℕ) (x : ℚˣ) : ℕ := ((word x).map f).sum

def delta (v p : ℕ) : ℕ := if v = p then 1 else 0

def order (v : ℕ) (x : ℚˣ) : ℕ := weight (delta v) x

def unitGen (v p : ℕ) : ℤ := if v = p then 1 else if p = 0 then -1 else p

def unitPart (v : ℕ) (x : ℚˣ) : ℤ := evaluate (unitGen v) x

theorem product_powers {M : Type*} [Monoid M] (l : List ℕ) (b : M) (f : ℕ → ℕ) :
    (l.map (fun i => b ^ f i)).prod = b ^ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,pow_add]

theorem powers_product {M : Type*} [CommMonoid M] (l : List ℕ) (f : ℕ → M) (n : ℕ) :
    (l.map (fun i => (f i)^n)).prod = (l.map f).prod ^ n := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,mul_pow]

theorem order_unit (v : ℕ) (hv : v ≠ 0) (x : ℚˣ) :
    (v : ℚ) ^ order v x * (unitPart v x : ℚ) = (x : ℚ) * ((x : ℚ).den : ℚ)^2 := by
  unfold order weight unitPart evaluate
  rw [← word_value, ← product_powers, Int.cast_list_prod,
    List.map_map, ← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  by_cases h : v = p
  · subst p
    simp [delta,unitGen,value,hv]
  by_cases hp : p = 0
  · subst p
    simp [delta,unitGen,value,h]
  simp [delta,unitGen,value,h,hp]

theorem evaluate_congr {f g : ℕ → ℤ} (x : ℚˣ) (h : ∀ p, Generator p → f p = g p) :
    evaluate f x = evaluate g x :=
  congrArg List.prod (List.map_congr_left fun p hp => h p (generator_mem x hp))

theorem combine (v : ℕ) (x y : ℚˣ) (r : ℤ) (e : ℕ → ℕ) (g : ℕ → ℤ)
    (h : ∀ p q, Generator p → Generator q →
      entry p q v = r ^ (e p * e q) * g p ^ delta v q * g q ^ delta v p) :
    symbol v x y = r ^ (weight e x * weight e y) *
      evaluate g x ^ order v y * evaluate g y ^ order v x := by
  have row (p : ℕ) (hp : Generator p) :
      evaluate (fun q => entry p q v) y =
      r ^ (e p * weight e y) * g p ^ order v y * evaluate g y ^ delta v p := by
    rw [evaluate_congr y (fun q hq => h p q hp hq)]
    unfold evaluate order weight
    rw [List.prod_map_mul,List.prod_map_mul,product_powers,product_powers,powers_product,
      List.sum_map_mul_left]
  unfold symbol
  rw [evaluate_congr x row]
  unfold evaluate order weight
  rw [List.prod_map_mul,List.prod_map_mul,product_powers,powers_product,product_powers,
    List.sum_map_mul_right]

theorem real_table (p q : ℕ) :
    entry p q 0 = (-1)^(delta 0 p * delta 0 q) := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      simp [entry,negRow,pulse,delta]
    simp [entry,negRow,pulse,delta,hq,Ne.symm hq]
  by_cases hq : q = 0
  · subst q
    simp [entry,negRow,pulse,delta,hp,Ne.symm hp]
  simp [entry,negRow,twoRow,oddPair,pulse,delta,hp,hq,Ne.symm hp,Ne.symm hq]

theorem real_order (x : ℚˣ) : order 0 x = if (x : ℚ) < 0 then 1 else 0 := by
  have h (n : ℕ) : (n.primeFactorsList.map (delta 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [delta, ite_eq_right (Nat.prime_of_mem_primeFactorsList hq).ne_zero.symm]
  unfold order weight word
  split <;> simp [h,delta]

theorem real_formula (x y : ℚˣ) :
    symbol 0 x y = if (x : ℚ) < 0 ∧ (y : ℚ) < 0 then -1 else 1 := by
  have h (u : ℚˣ) : evaluate (fun _ => 1) u = 1 := by
    refine List.prod_eq_one fun a ha => ?_
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  rw [combine 0 x y (-1) (delta 0) (fun _ => 1) (fun p q _ _ => by simp [real_table]),
    h, h, ← show order 0 x = weight (delta 0) x from rfl,
    ← show order 0 y = weight (delta 0) y from rfl, real_order,real_order]
  split_ifs <;> simp_all

theorem odd_table {v : ℕ} [hv : Fact v.Prime] (h : v ≠ 2) (p q : ℕ) :
    entry p q v = ((-1)^(v/2))^(delta v p * delta v q) *
      legendreSym v (unitGen v p) ^ delta v q * legendreSym v (unitGen v q) ^ delta v p := by
  have hv₀ := hv.out.ne_zero
  have hm := (legendreSym.at_neg_one h).trans
    (ZMod.χ₄_eq_neg_one_pow (hv.out.mod_two_eq_one_iff_ne_two.mpr h))
  by_cases hp : v = p
  · subst p
    by_cases hq : v = q
    · subst q
      simp [entry,negRow,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,hm]
    by_cases hq₀ : q = 0
    · subst q
      simp [entry,negRow,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,hm]
    by_cases hq₂ : q = 2
    · subst q
      simp [entry,twoRow,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out]
    simp [entry,oddPair,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,hq,hq₀,hq₂]
  by_cases hq : v = q
  · subst q
    by_cases hp₀ : p = 0
    · subst p
      simp [entry,negRow,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,hm]
    by_cases hp₂ : p = 2
    · subst p
      simp [entry,twoRow,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,Ne.symm h]
    simp [entry,oddPair,pulse,hv₀,h,delta,unitGen,residue_at_prime hv.out,hp,hp₀,hp₂,Ne.symm hp]
  simp [entry,negRow,twoRow,oddPair,pulse,hv₀,h,delta,hp,hq]

theorem odd_formula {v : ℕ} [Fact v.Prime] (h : v ≠ 2) (x y : ℚˣ) :
    symbol v x y = (-1) ^ (v/2 * (order v x * order v y)) *
      legendreSym v (unitPart v x) ^ order v y * legendreSym v (unitPart v y) ^ order v x := by
  have hu (z : ℚˣ) : legendreSym v (unitPart v z) =
      evaluate (fun p => legendreSym v (unitGen v p)) z := by
    change legendreSym.hom v ((word z).map (unitGen v)).prod = _
    rw [map_list_prod,List.map_map]
    rfl
  rw [hu,hu,pow_mul]
  exact combine v x y ((-1)^(v/2)) (delta v) _ (fun p q _ _ => odd_table h p q)

def epsilon (p : ℕ) : ℕ := if p = 0 then 1 else if p = 2 then 0 else p/2

theorem epsilon_square (n : ℕ) : (-1 : ℤ) ^ (n*n) = (-1)^n := by
  rw [pow_mul]
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_one_pow, one_pow]
  · rw [h.neg_one_pow, h.neg_one_pow]

theorem dyadic_table (p q : ℕ) :
    entry p q 2 = (-1)^(epsilon p * epsilon q) *
      ZMod.χ₈ (unitGen 2 p) ^ delta 2 q * ZMod.χ₈ (unitGen 2 q) ^ delta 2 p := by
  have h₈ : ZMod.χ₈ (-1) = 1 := by decide +kernel
  by_cases hp₀ : p = 0
  · subst p
    by_cases hq₀ : q = 0
    · subst q
      simp [entry,negRow,pulse,epsilon,delta]
    by_cases hq₂ : q = 2
    · subst q
      simp [entry,negRow,epsilon,delta,unitGen,h₈]
    simp [entry,negRow,pulse,epsilon,delta,hq₀,hq₂,Ne.symm hq₂]
  by_cases hq₀ : q = 0
  · subst q
    by_cases hp₂ : p = 2
    · subst p
      simp [entry,negRow,epsilon,delta,unitGen,h₈]
    simp [entry,negRow,pulse,epsilon,delta,hp₀,hp₂,Ne.symm hp₂]
  by_cases he : p = q
  · subst q
    by_cases hp₂ : p = 2
    · subst p
      simp [entry,negRow,epsilon,delta,unitGen]
    simp [entry,negRow,pulse,epsilon,delta,hp₀,hp₂,Ne.symm hp₂,epsilon_square]
  by_cases hp₂ : p = 2
  · subst p
    simp [entry,twoRow,pulse,epsilon,delta,unitGen,hq₀,he,Ne.symm he]
  by_cases hq₂ : q = 2
  · subst q
    simp [entry,twoRow,pulse,epsilon,delta,unitGen,hp₀,hp₂,Ne.symm hp₂]
  simp [entry,oddPair,pulse,epsilon,delta,hp₀,hp₂,hq₀,hq₂,Ne.symm hp₂,Ne.symm hq₂,he]

theorem epsilon_unit (x : ℚˣ) : (-1)^(weight epsilon x) = ZMod.χ₄ (unitPart 2 x) := by
  have h₄ : ZMod.χ₄ (-1) = -1 := by decide +kernel
  unfold unitPart evaluate weight
  rw [← product_powers, Int.cast_list_prod,map_list_prod,List.map_map,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  rcases generator_mem x hp with rfl|h
  · simp [epsilon,unitGen,h₄]
  by_cases h₂ : p = 2
  · subst p
    simp [epsilon,unitGen]
  simp [epsilon,unitGen,h.ne_zero,h₂,Ne.symm h₂,
    ZMod.χ₄_eq_neg_one_pow (h.mod_two_eq_one_iff_ne_two.mpr h₂)]

theorem dyadic_formula (x y : ℚˣ) :
    symbol 2 x y = (-1) ^ (weight epsilon x * weight epsilon y) *
      ZMod.χ₈ (unitPart 2 x) ^ order 2 y * ZMod.χ₈ (unitPart 2 y) ^ order 2 x := by
  have hu (z : ℚˣ) : ZMod.χ₈ (unitPart 2 z) =
      evaluate (fun p => ZMod.χ₈ (unitGen 2 p)) z := by
    unfold unitPart evaluate
    rw [Int.cast_list_prod,map_list_prod,List.map_map,List.map_map]
    rfl
  rw [hu,hu]
  exact combine 2 x y (-1) epsilon _ (fun p q _ _ => dyadic_table p q)

theorem unitPart_ne_zero (v : ℕ) [hv : Fact v.Prime] (x : ℚˣ) :
    (unitPart v x : ZMod v) ≠ 0 := by
  unfold unitPart evaluate
  rw [Int.cast_list_prod,List.map_map]
  have h (p : ℕ) (hp : Generator p) : (unitGen v p : ZMod v) ≠ 0 := by
    by_cases he : v = p
    · simp [unitGen,he]
    rcases hp with rfl|hp
    · simp [unitGen,he]
    have : Fact p.Prime := ⟨hp⟩
    simpa [unitGen,he,hp.ne_zero] using ZMod.prime_ne_zero v p he
  generalize hh : word x = l
  have hg (p : ℕ) (hp : p ∈ l) := h p (generator_mem x (by rwa [hh]))
  clear hh
  induction l with
  | nil => exact one_ne_zero
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_ne_zero (hg p List.mem_cons_self) (ih fun q hq => hg q (List.mem_cons_of_mem _ hq))

theorem place_valid (v : ℕ) (x : ℚˣ) (h : v ∈ places x) : v = 0 ∨ Nat.Prime v := by
  simp only [places, Finset.mem_insert,List.mem_toFinset] at h
  rcases h with h|rfl|h
  · exact Or.inl h
  · exact Or.inr Nat.prime_two
  exact generator_mem x h

end Hilbert
end OddOrderTranscendentalBrauerAndEnriquesTowers
