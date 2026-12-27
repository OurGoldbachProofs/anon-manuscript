import EffectiveCharacterSumsAndLinnik.PaleyDiscriminants
import EffectiveCharacterSumsAndLinnik.EulerCertificates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

def samplePrefix (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => samplePrefix p i + if binaryPower (i+1) p 26 (p/2) = 1 then 1 else -1

theorem sample_correct {p : ℕ} [hp : Fact p.Prime] (h : p/2 < 2^26) (n : ℕ) (hn : n < p) :
    prefixSum (quadCharacter p) n = (samplePrefix p n : ℂ) := by
  induction n with
  | zero => simp [prefixSum, samplePrefix]
  | succ n ih =>
    have hn0 : ((n+1:ℕ) : ZMod p) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have hq := quad_value (q := p) (n+1:ℕ)
    rw [Int.cast_natCast] at hq
    have e : binaryPower (n+1) p 26 (p/2) = 1 ↔ IsSquare ((n+1:ℕ) : ZMod p) := by
      rw [ZMod.euler_criterion p hn0, ← binaryPower_spec _ _ _ _ h]
      have l : binaryPower (n+1) p 26 (p/2) < p := by
        rw [binaryPower]
        exact Nat.mod_lt _ hp.out.pos
      constructor
      · intro he
        rw [he, Nat.cast_one]
      · intro he
        have a := congrArg ZMod.val he
        let : Fact (1 < p) := ⟨hp.out.one_lt⟩
        rwa [ZMod.val_natCast_of_lt l, ZMod.val_one] at a
    rw [prefixSum, Finset.sum_Icc_succ_top (by omega), ← prefixSum, ih (by omega), hq,
      samplePrefix, Int.cast_add]
    split
    · rename_i ht
      rw [(legendreSym.eq_one_iff' p hn0).mpr (e.mp ht)]
    · rename_i ht
      rw [(legendreSym.eq_neg_one_iff' p).mpr (mt e.mpr ht)]

theorem sample_one : ∃ hp : Fact (Nat.Prime 71),
    prefixSum (@quadCharacter 71 hp) 20 = 10 := by
  let h : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  refine ⟨h, ?_⟩
  rw [sample_correct (by decide) 20 (by decide),
    show samplePrefix 71 20 = 10 by decide +kernel]
  norm_num

theorem sample_two : ∃ hp : Fact (Nat.Prime 311),
    prefixSum (@quadCharacter 311 hp) 109 = 25 := by
  let h : Fact (Nat.Prime 311) := ⟨by norm_num⟩
  refine ⟨h, ?_⟩
  rw [sample_correct (by decide) 109 (by decide),
    show samplePrefix 311 109 = 25 by decide +kernel]
  norm_num

theorem even_center {q : ℕ} [Fact (1 < q)] {χ : DirichletCharacter ℂ q}
    (h : χ.Even) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N:ℤ)) N, χ j = 2 * prefixSum χ N := by
  have he : Finset.Icc (-(N:ℤ)) N =
      insert 0 ((Finset.Icc 1 N).image (fun i : ℕ => (i:ℤ)) ∪
        (Finset.Icc 1 N).image (fun i : ℕ => -(i:ℤ))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hj
      rcases lt_trichotomy j 0 with u|u|u
      · exact Or.inr (Or.inr ⟨(-j).toNat, by omega, by omega⟩)
      · exact Or.inl u
      · exact Or.inr (Or.inl ⟨j.toNat, by omega, by omega⟩)
    · rintro (rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> omega
  rw [he, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · simp [prefixSum,h.eval_neg, two_mul, MulChar.map_zero]
  · intro i _ j _ e
    dsimp only at e
    omega
  · intro i _ j _ e
    dsimp only at e
    omega
  · rw [Finset.disjoint_left]
    intro j hj h'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h'
    simp only [Finset.mem_Icc] at hi hk
    omega
  · simp

end EffectiveCharacterSumsAndLinnik
