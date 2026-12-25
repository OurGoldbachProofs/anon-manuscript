import TwistCompatibility.Genus2.Curves.Descent

namespace TwistCompatibility.Genus2.Curves.Pullback

local notation "𝔹" => ZMod 2
abbrev Word := ℕ → 𝔹

def bit (r i : ℕ) : 𝔹 := if r.testBit i then 1 else 0

def pairing (n r : ℕ) (x : Word) : 𝔹 :=
  ∑ i ∈ Finset.range n, bit r i * x i

theorem pairing_dot (n r : ℕ) (x : Word) :
    bits n r ⬝ᵥ (fun i : Fin n => x i.val) = pairing n r x :=
  Fin.sum_univ_eq_sum_range (fun i => bit r i * x i) n

theorem pairing_xor (n r s : ℕ) (x : Word) :
    pairing n (r ^^^ s) x = pairing n r x + pairing n s x := by
  rw [← pairing_dot, ← pairing_dot, ← pairing_dot, bits_xor, add_dotProduct]

theorem pairing_add (n r : ℕ) (x y : Word) :
    pairing n r (x + y) = pairing n r x + pairing n r y := by
  simp [pairing,mul_add, Finset.sum_add_distrib]

theorem pairing_mod (n r : ℕ) (x : Word) :
    pairing n (r % (2^n)) x = pairing n r x := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [bit,Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]

def tail (x : Word) : Word := fun i => x (4+i)

theorem pairing_cons (n : ℕ) {u : ℕ} (hu : u < 16) (r : ℕ) (x : Word) :
    pairing (4+n) (u + 16*r) x = pairing 4 u x + pairing n r (tail x) := by
  have he : (u + 16*r) % 2^4 = u := by
    rw [show 2^4 = (16:ℕ) by rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have ht : (u + 16*r) >>> 4 = r := by
    rw [Nat.shiftRight_eq_div_pow, show 2^4 = (16:ℕ) by rfl, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hu, zero_add]
  have h1 := pairing_mod 4 (u + 16*r) x
  rw [he] at h1
  rw [h1, pairing, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change bit (u + 16*r) (4+i) * x (4+i) = bit r i * x (4+i)
  have hbit := Nat.testBit_shiftRight (i := 4) (j := i) (u + 16*r)
  rw [ht] at hbit
  simp [bit,hbit]

def layer (e : ℕ) (x : Word) : Word := fun i => bit e (i/4) * x (i%4)

theorem pairing_layers (n e y : ℕ) (x : Word) :
    pairing (4*n) y (layer e x) =
      ∑ j ∈ Finset.range n, bit e j * pairing 4 (y >>> (4*j)) x := by
  induction n with
  | zero => simp [pairing]
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, ←ih, pairing, Finset.sum_range_add]
    congr 1
    rw [pairing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have hd : (4*n+i)/4 = n := by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt h, add_zero]
    have hm : (4*n+i)%4 = i := by rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    simp only [layer,hd,hm]
    have hb : bit (y >>> (4*n)) i = bit y (4*n+i) := by simp [bit,Nat.testBit_shiftRight]
    rw [hb,mul_left_comm]

theorem pairing_part (e i y : ℕ) (x : Word) :
    pairing 4 (if e.testBit i then y &&& 15 else 0) x = bit e i * pairing 4 y x := by
  have hm : y &&& 15 = y % 2^4 := Nat.and_two_pow_sub_one_eq_mod y 4
  rw [hm,bit]
  split
  · rw [pairing_mod, one_mul]
  · simp [pairing,bit]

theorem restriction (p y e : ℕ) (he : e < codes p) (x : Word) :
    pairing 4 (restrictScalar y e) x = pairing (2*half p) y (layer e x) := by
  simp only [restrictScalar,pairing_xor,pairing_part]
  by_cases h : p = 0
  · subst p
    change e < 2 at he
    have h1 : bit e 1 = 0 := by simp [bit,Nat.testBit_lt_two_pow (show e < 2^1 from he)]
    have h2 : bit e 2 = 0 := by simp [bit,Nat.testBit_lt_two_pow (show e < 2^2 by omega)]
    rw [show 2*half 0 = 4*1 from rfl, pairing_layers]
    simp [h1,h2]
  by_cases h' : p = 2
  · subst p
    rw [show 2*half 2 = 4*3 from rfl, pairing_layers]
    simp [Finset.sum_range_succ]
  · have h4 : e < 4 := by simpa [codes,h,h'] using he
    have h2 : bit e 2 = 0 := by simp [bit,Nat.testBit_lt_two_pow (show e < 2^2 from h4)]
    rw [show 2*half p = 4*2 by simp [half,h,h'], pairing_layers]
    simp [Finset.sum_range_succ,h2]

theorem restriction_bounded (y e : ℕ) : restrictScalar y e < 16 := by
  have h (a : ℕ) (b : Bool) : (if b then a &&& 15 else 0) < 2^4 := by
    split
    · exact Nat.and_lt_two_pow _ (by decide)
    · decide
  exact Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow (h _ _) (h _ _)) (h _ _)

def localVector (p : ℕ) : List ℤ → Word → Word
  | [], _ => 0
  | a :: s, x => layer (scalar p a) x + localVector p s (tail x)

theorem pullback (p y : ℕ) (s : List ℤ) (x : Word)
    (hs : ∀ a ∈ s, scalar p a < codes p) :
    pairing (4*s.length) (s.foldr (fun a z => restrictScalar y (scalar p a) + 16*z) 0) x =
    pairing (2*half p) y (localVector p s x) := by
  induction s generalizing x with
  | nil => simp [localVector,pairing]
  | cons a s ih =>
    rw [List.length_cons,Nat.mul_succ, add_comm _ 4,List.foldr_cons,pairing_cons _
      (restriction_bounded _ _), restriction _ _ _ (hs a List.mem_cons_self),ih,
      localVector,pairing_add]
    exact fun u h => hs u (List.mem_cons_of_mem _ h)

end TwistCompatibility.Genus2.Curves.Pullback
