import TwistCompatibility.Elliptic.GlobalPlaces.Reciprocity

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p : ℕ} [Fact p.Prime]

def oddCode (x : Odd.Class) := 2*x.1.val + x.2.val

theorem oddCode_add (x y : Odd.Class) : oddCode (x+y) = oddCode x ^^^ oddCode y := by
  revert x y
  decide +kernel

theorem oddCode_inj : Function.Injective oddCode := by
  unfold Function.Injective
  decide +kernel

def reading (p : ℕ) [Fact p.Prime] (x : ℤ) :=
  if p = 2 then DyadicPadic.code (DyadicPadic.cl2 x) else oddCode (Odd.cl (x : ℚ_[p]))

theorem reading_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reading p (a*b) = reading p a ^^^ reading p b := by
  unfold reading
  split
  · rw [Int.cast_mul,DyadicPadic.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb),
      DyadicPadic.code_add]
  rw [Int.cast_mul,Odd.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb),oddCode_add]

theorem reading_prime (p : ℕ) [Fact p.Prime] :
    reading p p = if p == 2 then 4 else 2 := by
  by_cases hp : p = 2
  · subst p
    simp only [reading,↓reduceIte,Nat.cast_ofNat,Int.cast_ofNat,cl_two]
    rfl
  simp only [reading,hp,↓reduceIte,Int.cast_natCast,Odd.cl_prime,beq_iff_eq]
  rfl

theorem power_sound (a n k : ℕ) (h : power p a n k ≠ p) :
    (power p a n k : ZMod p) = (a : ZMod p)^k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [power]
    | succ k => exact False.elim (h rfl)
  | succ n ih =>
    cases k with
    | zero => simp [power]
    | succ k =>
      rw [power] at h ⊢
      split
      · rename_i he
        simp [he] at h
      rename_i he
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ (by simpa using he)]
      split
      · rename_i ht
        simp only [beq_iff_eq] at ht
        rw [← pow_add,← pow_succ]
        congr 1
        omega
      · rename_i ht
        simp only [beq_iff_eq] at ht
        rw [Nat.cast_one,mul_one,← pow_add]
        congr 1
        omega

theorem odd_unit_reading {a : ℤ} (hp : p ≠ 2) (ha : a % p ≠ 0) (hl : unit p a < 4) :
    reading p a = unit p a := by
  have hn : (a : ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  have hd : Odd.cl (a : ℚ_[p]) = (0,Odd.bit (a : ZMod p)) := by
    simpa only [PadicInt.coe_intCast,map_intCast] using
      Odd.cl_unit (x := (a : ℤ_[p])) (by rwa [map_intCast])
  let x := power p (a%p).toNat 32 ((p-1)/2)
  have ht : (a%p).toNat = (a : ZMod p).val := by
    rw [← ZMod.val_intCast,Int.toNat_natCast]
  have hodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have he (hx : x ≠ p) : (x : ZMod p) = (a : ZMod p)^(p/2) := by
    dsimp only [x] at hx ⊢
    rw [power_sound _ _ _ hx,ht,ZMod.natCast_zmod_val,show (p-1)/2 = p/2 by omega]
  simp only [unit,beq_iff_eq,hp,↓reduceIte,reading,hd] at hl ⊢
  change oddCode (0,Odd.bit (a : ZMod p)) = if x = 1 then 0 else if x = p-1 then 1 else 32
  have hl' : (if x = 1 then 0 else if x = p-1 then 1 else 32) < 4 := hl
  have hp' := (Fact.out : p.Prime).one_lt
  split
  · rename_i h
    have hs := (ZMod.euler_criterion p hn).mpr (by rw [← he (by omega),h,Nat.cast_one])
    rw [Odd.bit,ite_eq_left hs]
    rfl
  split
  · rename_i h
    have hs : ¬IsSquare (a : ZMod p) := by
      rw [ZMod.euler_criterion p hn,← he (by omega),h]
      intro hk
      have hv := congrArg ZMod.val hk
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_one] at hv
      omega
    rw [Odd.bit,ite_eq_right hs]
    rfl
  split_ifs at hl'; omega

theorem two_unit_reading {a : ℤ} (ha : a % 2 ≠ 0) : reading 2 a = unit 2 a := by
  have hr : (a%8).toNat = (a : ZMod 8).val := by
    change (a % (↑(8:ℕ):ℤ)).toNat = _
    rw [← ZMod.val_intCast,Int.toNat_natCast]
  have hu : (DyadicPadic.red (a : ℤ_[2])).val%2 = 1 := by
    rw [map_intCast,← hr]
    omega
  have h := DyadicPadic.cl_unit hu
  rw [map_intCast,PadicInt.coe_intCast] at h
  simp only [reading,unit,↓reduceIte,h,hr]
  exact (by decide : ∀ x : ZMod 8, DyadicPadic.code (0,DyadicPadic.bits x) = x.val/2) _

theorem strip_sound (n : ℕ) (a : ℤ) (h : strip p n a < radix p) :
    a ≠ 0 ∧ reading p a = strip p n a := by
  induction n generalizing a with
  | zero => simp [strip,radix] at h; split at h <;> contradiction
  | succ n ih =>
    rw [strip] at h ⊢
    split
    · rename_i he
      have he' : a % p = 0 := by simpa using he
      simp only [he,↓reduceIte] at h
      have hl : strip p n (a/p) < radix p := by
        by_cases hp : p = 2
        · simp only [radix,beq_iff_eq,hp,↓reduceIte] at h ⊢
          have h' := Nat.xor_lt_two_pow (by decide : 4 < 2^3) h
          rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h'
        simp only [radix,beq_iff_eq,hp,↓reduceIte] at h ⊢
        have h' := Nat.xor_lt_two_pow (by decide : 2 < 2^2) h
        rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h'
      obtain ⟨hn,hu⟩ := ih _ hl
      have hc : a ≠ 0 := by rintro rfl; simp at hn
      refine ⟨hc,?_⟩
      have ht := reading_mul (p := p)
        (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hn
      rw [Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr he'),reading_prime,hu] at ht
      exact ht
    rename_i he
    have he' : a % p ≠ 0 := by simpa using he
    simp only [he] at h
    refine ⟨fun ht => he' (by simp [ht]),?_⟩
    by_cases hp : p = 2
    · subst p
      exact two_unit_reading (by simpa using he')
    exact odd_unit_reading hp he' (by simpa [radix,hp] using h)

theorem sc_sound {x : ℤ} (h : sc p x < radix p) : x ≠ 0 ∧ reading p x = sc p x :=
  strip_sound 48 x h

end TwistCompatibility.Elliptic.GlobalPlaces
