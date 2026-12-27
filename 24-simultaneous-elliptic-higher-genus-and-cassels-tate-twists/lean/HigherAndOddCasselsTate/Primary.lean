import HigherAndOddCasselsTate.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Primary
open AddSubgroup Module

variable {G D : Type} [AddCommGroup G] [AddCommGroup D] {p : ℕ}

/-- The subgroup p^j G[p^(j+1)]. -/
def layer (p j : ℕ) (G : Type) [AddCommGroup G] : AddSubgroup G where
  carrier := {z | p • z = 0 ∧ ∃ y, p^j • y = z}
  zero_mem' := ⟨smul_zero _,0,smul_zero _⟩
  add_mem' := by
    rintro a b ⟨ha,x,rfl⟩ ⟨hb,y,rfl⟩
    exact ⟨by rw [smul_add,ha,hb,add_zero],x+y,smul_add _ _ _⟩
  neg_mem' := by
    rintro a ⟨ha,x,rfl⟩
    exact ⟨by rw [smul_neg,ha,neg_zero],-x,smul_neg _ _⟩

theorem collapse (m : ℕ) (short : ∀ x : G, (p*m) • x = 0 → m • x = 0)
    (x : G) (n : ℕ) (h : p^n • x = 0) : m • x = 0 := by
  induction n generalizing x with
  | zero => simp only [pow_zero,one_smul] at h; rw [h,smul_zero]
  | succ n ih =>
    apply short
    rw [mul_comm,mul_smul]
    apply ih
    rwa [← mul_smul,← pow_succ]

theorem no_longer_chain_4
    (short : ∀ x : G, (8:ℕ) • x = 0 → (4:ℕ) • x = 0)
    (x : G) (n : ℕ) (h : (2^n:ℕ) • x = 0) : (4:ℕ) • x = 0 :=
  collapse (p := 2) 4 short x n h

theorem from_empty {j : ℕ} (zero : Nat.card (layer p j G) = 1)
    (x : G) (n : ℕ) (h : p^n • x = 0) : p^j • x = 0 := by
  apply collapse (p := p) _ _ x n h
  intro y hy
  have hz : p^j • y ∈ layer p j G := ⟨by rwa [← mul_smul], y,rfl⟩
  have sub := (Nat.card_eq_one_iff_unique.mp zero).1
  exact congrArg Subtype.val (sub.elim (⟨_,hz⟩ : layer p j G) 0)

lemma size_of_killed (p : ℕ) (h : ∀ x : G, p • x = 0) :
    Nat.card (layer p 0 G) = Nat.card G := by
  have e : layer p 0 G = ⊤ := by
    apply top_unique
    exact fun x _ => ⟨h x,x,by simp⟩
  rw [e]
  exact Nat.card_congr (topEquiv (G := G)).toEquiv

lemma linear_model [Finite G] [Fact p.Prime] [Module (ZMod p) G]
    (n : ℕ) (count : Nat.card G = p^n) : Nonempty (G ≃+ (Fin n → ZMod p)) := by
  let _ : Module.Finite (ZMod p) G := Module.Finite.of_finite
  have d : finrank (ZMod p) G = n := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have f := Module.natCard_eq_pow_finrank (K := ZMod p) (V := G)
    rw [Nat.card_zmod] at f
    exact f.symm.trans count
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod p) G (Fin n → ZMod p)
    (by rw [finrank_pi,Fintype.card_fin,d])).toAddEquiv⟩

theorem elementary [Finite G] [Fact p.Prime] (h : ∀ x : G, p • x = 0)
    (n : ℕ) (count : Nat.card G = p^n) :
    Nonempty (G ≃+ (Fin n → ZMod p)) := by
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule h
  exact linear_model n count

/-- A nonzero last layer of a finite perfectly paired group cannot be
cyclic. The proof only needs the order bound for the first tail. -/
theorem small_tail [Finite G] [Fact p.Prime] (B : Perfect G D)
    (primary : ∀ x : G, ∃ n : ℕ, p^n • x = 0)
    (bound : Nat.card (layer p 1 G) ≤ p) : ∀ x : G, p • x = 0 := by
  classical
  obtain ⟨w,hw⟩ := Finite.exists_max (fun x => Nat.find (primary x))
  have kill (y : G) : p^(Nat.find (primary w)) • y = 0 := by
    rw [← Nat.sub_add_cancel (hw y),pow_add,mul_smul,Nat.find_spec (primary y),smul_zero]
  generalize he : Nat.find (primary w) = m at kill
  cases m with
  | zero =>
    intro x
    have a := kill x
    simp only [pow_zero,one_smul] at a
    rw [a,smul_zero]
  | succ k =>
    cases k with
    | zero => simpa using kill
    | succ j =>
      have mem (x : G) : p^(j+1) • x ∈ layer p 1 G :=
        ⟨by rw [← mul_smul,← pow_succ']; exact kill x, p^j • x, by rw [pow_one,← mul_smul,pow_succ']⟩
      let v := p^(j+1) • w
      have ne : v ≠ 0 := Nat.find_min (primary w) (m := j+1) (by omega)
      have ord : addOrderOf v = p := addOrderOf_eq_prime (mem w).1 ne
      have eq : zmultiples v = layer p 1 G := eq_of_le_of_card_ge
        (zmultiples_le.mpr (mem w)) (by rw [Nat.card_zmultiples,ord]; exact bound)
      exfalso
      apply ne
      apply B.separates
      intro y
      have h := mem y
      rw [← eq,mem_zmultiples_iff] at h
      obtain ⟨a,ha⟩ := h
      change B.pair (p^(j+1) • w) y = 0
      rw [map_nsmul,AddMonoidHom.smul_apply,← map_nsmul,← ha,map_zsmul]
      change a • (B.pair w (p^(j+1) • w)) = 0
      rw [map_nsmul,B.alt,smul_zero,smul_zero]

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem rank_one [Finite G] [Fact p.Prime] (B : Perfect G D)
    (primary : ∀ x : G, ∃ n : ℕ, p^n • x = 0)
    (A : Layers K V W) (t : ℕ)
    (first : Nat.card (layer p 0 G) = p^A.dimOne)
    (tail : Nat.card (layer p 1 G) = p^A.dimTwo)
    (dim : finrank K V = A.tors + 1 + 2*t)
    (r : finrank K (LinearMap.range A.first) = 2*t) :
    A.rank = 1 ∧ Nonempty (G ≃+ (Fin (2*t) → ZMod p)) := by
  have a := A.first.finrank_range_add_finrank_ker
  have b := A.imageOne
  have c := A.kummer
  have small : A.dimTwo ≤ 1 := by omega
  have kill := small_tail B primary (p := p) (by
    rw [tail]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with h | h
    · rw [h,pow_zero]; exact (Fact.out : p.Prime).one_le
    rw [h,pow_one])
  have no : A.dimTwo = 0 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    change p ^ A.dimTwo = p ^ 0
    rw [← tail,pow_zero]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun x y => ?_⟩,inferInstance⟩
    have z (u : layer p 1 G) : u.val = 0 := by
      obtain ⟨v,hv⟩ := u.property.2
      rw [← hv,pow_one,kill]
    exact Subtype.ext ((z x).trans (z y).symm)
  refine ⟨by omega,elementary kill _ ?_⟩
  rw [← size_of_killed p kill, first, show A.dimOne = 2*t by omega]

theorem two_layers (A : Layers K V W) (s t : ℕ)
    (dim : finrank K V = A.tors + 2*t + 2*s)
    (one : finrank K (LinearMap.range A.first) = 2*t)
    (two : finrank K (LinearMap.range A.second) = 2*s) :
    A.rank = 0 ∧ A.dimOne = 2*t+2*s ∧ A.dimTwo = 2*s ∧ A.dimThree = 0 := by
  have a := A.first.finrank_range_add_finrank_ker
  have b := A.second.finrank_range_add_finrank_ker
  have c := A.kummer
  have d := A.imageOne
  have e := A.imageTwo
  have f := A.sourceTwo
  omega

end Primary

end HigherAndOddCasselsTate
