import Mathlib
import EffectiveWaringAndMahler.PowerLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.OddPrimeSums

variable {p : ℕ} [Fact p.Prime]

def residuesAt (p k : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.image fun x : ZMod p => x^k

theorem zeroResidue {k : ℕ} (hk : 0 < k) : (0 : ZMod p) ∈ residuesAt p k :=
  Finset.mem_image.mpr ⟨0,Finset.mem_univ _,zero_pow hk.ne'⟩

theorem residueSize {k : ℕ} (hk : 0 < k) :
    p-1 ≤ k*((residuesAt p k).card-1) := by
  let S := (Finset.univ : Finset (ZMod p)).erase 0
  let T := (residuesAt p k).erase 0
  have maps : ∀ x ∈ S, x^k ∈ T := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨pow_ne_zero k (Finset.mem_erase.mp hx).1,
      Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  have h : S.card ≤ k*T.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun x => x^k) maps
    intro y _
    refine le_trans ?_ (Polynomial.card_roots_X_pow_sub_C hk y)
    refine le_trans (Finset.card_le_card ?_) (Multiset.toFinset_card_le _)
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk y)]
    simp [Polynomial.IsRoot,(Finset.mem_filter.mp hx).2]
  unfold S T at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card,
    Finset.card_erase_of_mem (zeroResidue hk)] at h
  exact h

theorem growingSums {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ∃ S : Finset (ZMod p), min p (j*((residuesAt p k).card-1)+1) ≤ S.card ∧
      ∀ x ∈ S, ∃ l : List ℕ, l.length = j ∧ (PowerLists.totalPower k l : ZMod p) = x := by
  induction j with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨[],rfl,by simp [PowerLists.totalPower]⟩
  | succ j ih =>
    obtain ⟨S,hs,hl⟩ := ih
    have hp : p.Prime := Fact.out
    have hs' : S.Nonempty := Finset.card_pos.mp (by have := hp.pos; omega)
    have hu : (residuesAt p k).Nonempty := ⟨0,zeroResidue hk⟩
    refine ⟨Finset.image₂ (· + ·) (residuesAt p k) S,?_,?_⟩
    · refine le_trans ?_ (ZMod.cauchy_davenport hp hu hs')
      rw [Nat.succ_mul]
      have := Finset.card_pos.mpr hu
      omega
    intro y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := Finset.mem_image₂.mp hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hh,rfl⟩ := hl z hz
    exact ⟨b.val :: l,by simp [hh],by simp [PowerLists.sumHead]⟩

theorem allResidues {k : ℕ} (hk : 0 < k) (x : ZMod p) :
    ∃ l : List ℕ, l.length = k ∧ (PowerLists.totalPower k l : ZMod p) = x := by
  obtain ⟨S,hs,hl⟩ := growingSums (p := p) hk k
  have hi := residueSize (p := p) hk
  have hu := S.card_le_univ
  have he : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card] at hu ⊢
    omega
  exact hl x (by rw [he];exact Finset.mem_univ _)

/-- Squaring permutes the finite group of units reducing to one. -/
theorem principalRoots {a : ℕ} (hodd : p ≠ 2)
    (f : ZMod (p^a) →+* ZMod p) (r : ℕ) (y : ZMod (p^a)) (hy : f y = 1) :
    ∃ x : ZMod (p^a), f x = 1 ∧ x^(2^r) = y := by
  have hp : p.Prime := Fact.out
  let S := {x : ZMod (p^a) // f x = 1}
  let g : S → S := fun x => ⟨x.val^2,by rw [map_pow,x.property,one_pow]⟩
  have hi : Function.Injective g := by
    intro x z h
    have he : x.val^2 = z.val^2 := congrArg Subtype.val h
    let t := x.val+z.val
    have ht : f t = (2 : ℕ) := by unfold t; rw [map_add,x.property,z.property];norm_num
    have hn : ¬ p ∣ t.val := by
      intro hd
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have heq : f t = 0 := by
        calc
          f t = f (t.val : ZMod (p^a)) := by rw [ZMod.natCast_zmod_val]
          _ = 0 := by rw [map_natCast,hh]
      have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp (ht.symm.trans heq)
      have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      have := hp.two_le
      omega
    have hu : IsUnit t := by
      have hv := (ZMod.isUnit_iff_coprime t.val (p^a)).mpr
        ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right a)
      rwa [ZMod.natCast_zmod_val] at hv
    apply Subtype.ext
    apply hu.mul_left_cancel
    unfold t
    linear_combination he
  have hs := Finite.surjective_of_injective hi
  induction r with
  | zero => exact ⟨y,hy,by simp⟩
  | succ r ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨x,hx⟩ := hs ⟨z,hz⟩
    have hx' : x.val^2 = z := congrArg Subtype.val hx
    exact ⟨x.val,x.property,by rw [pow_succ',pow_mul,hx',he]⟩

omit [Fact p.Prime] in
theorem unitAtOddPrime (hp : p.Prime) (ho : p ≠ 2) (r a n : ℕ) (ha : 1 ≤ a) :
    ∃ l : List ℕ, l.length ≤ 2^(r+2) ∧
      PowerLists.totalPower (2^r) l ≡ n [MOD p^a] ∧ ∃ x ∈ l, ¬ p ∣ x := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hl,he⟩ := allResidues (by positivity : 0 < 2^r) ((n : ZMod p)-1)
  let f := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  have ht : f ((n : ZMod (p^a))-PowerLists.totalPower (2^r) l) = 1 := by
    rw [map_sub,map_natCast,map_natCast,he];ring
  obtain ⟨x,hx,hu⟩ := principalRoots ho f r _ ht
  refine ⟨x.val :: l,?_,?_,x.val,by simp,?_⟩
  · rw [List.length_cons,hl,pow_add]
    have : 0 < 2^r := by positivity
    omega
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [PowerLists.sumHead,Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,hu,sub_add_cancel]
  · intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hv : f (x.val : ZMod (p^a)) = 0 := by rw [map_natCast,hz]
    rw [ZMod.natCast_zmod_val,hx] at hv
    exact one_ne_zero hv

end EffectiveWaringAndMahler.OddPrimeSums

#print axioms EffectiveWaringAndMahler.OddPrimeSums.zeroResidue
#print axioms EffectiveWaringAndMahler.OddPrimeSums.residueSize
#print axioms EffectiveWaringAndMahler.OddPrimeSums.growingSums
#print axioms EffectiveWaringAndMahler.OddPrimeSums.allResidues
#print axioms EffectiveWaringAndMahler.OddPrimeSums.principalRoots
#print axioms EffectiveWaringAndMahler.OddPrimeSums.unitAtOddPrime
