import TranscendentalK3AndEtaleBrauerObstructions.TkeSurface
import TranscendentalK3AndEtaleBrauerObstructions.TkeSpinorHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {R : Type*} [CommRing R] [Nontrivial R]

theorem split_point {M r : R} (h : r^2 = M) : Soluble M :=
  ⟨0,0,r,1,1,by simp [On,h],by simp [Nonzero]⟩

theorem real_place (M : ℕ) : Soluble (M:ℝ) :=
  split_point (Real.sq_sqrt (Nat.cast_nonneg M))

theorem root_point (M : R) {i r : R} (hi : i^2 = -1) (h : r^2 = i-1) :
    Soluble M := by
  refine ⟨i-1,1,r,0,0,⟨?_,?_⟩,by simp [Nonzero]⟩
  · simp [h]
  · linear_combination hi - h

variable {p : ℕ} [Fact p.Prime]

theorem two_nonsquare (hp : p % 8 = 5) : ¬ IsSquare (2:ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
  omega

theorem nonsquare_mul {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a*b) := by
  have na : a ≠ 0 := by rintro rfl; exact ha ⟨0,by simp⟩
  have nb : b ≠ 0 := by rintro rfl; exact hb ⟨0,by simp⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero na nb),map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha,quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  norm_num

theorem branch_choice (hp : p % 8 = 5) {i : ZMod p} (hi : i^2 = -1) :
    IsSquare (i-1) ↔ ¬ IsSquare (-i-1) := by
  have eq : (i-1)*(-i-1) = 2 := by linear_combination -hi
  constructor
  · intro h k
    exact two_nonsquare hp (eq ▸ h.mul k)
  · intro h
    by_contra g
    exact two_nonsquare hp (eq ▸ nonsquare_mul g h)

theorem root_unit (hp : p ≠ 2) {a : ℤ_[p]} (ha : PadicInt.toZMod a ≠ 0)
    (sqh : IsSquare (PadicInt.toZMod a)) : ∃ z : ℤ_[p], z^2 = a := by
  obtain ⟨r,hr⟩ := sqh
  let b := (r.val : ℤ_[p])
  have hb : PadicInt.toZMod b = r := by simp [b]
  have ub : IsUnit b := by
    by_contra h
    exact ha (by rw [hr,← hb,Ternary.mod_zero.mpr h,mul_zero])
  apply Ternary.root_lift (a := b)
  rw [PadicInt.isUnit_iff.mp ((Ternary.two_unit hp).mul ub),one_pow,
    ← PadicInt.not_isUnit_iff,← Ternary.mod_zero,map_sub,map_pow,hb,hr,sq,sub_self]

theorem branch_nonzero (hp : p ≠ 2) {i : ℤ_[p]} (hi : i^2 = -1) :
    PadicInt.toZMod (i-1) ≠ 0 := by
  rw [map_sub,map_one,sub_ne_zero]
  intro e
  have h := congrArg PadicInt.toZMod hi
  rw [map_pow,e,map_neg,map_one,one_pow] at h
  have k : PadicInt.toZMod (2 : ℤ_[p]) = 0 := by
    rw [map_ofNat]
    linear_combination h
  exact Ternary.mod_zero.mp k (Ternary.two_unit hp)

theorem ramified_point (hp : p % 8 = 5) (M : ℤ_[p]) : Soluble M := by
  have h₂ : p ≠ 2 := by omega
  obtain ⟨i,hi⟩ := root_unit h₂ (a := -1) (by simp)
    (by rw [map_neg,map_one,ZMod.exists_sq_eq_neg_one_iff]; omega)
  have e := congrArg PadicInt.toZMod hi
  rw [map_pow,map_neg,map_one] at e
  by_cases k : IsSquare (PadicInt.toZMod (i-1))
  · obtain ⟨r,hr⟩ := root_unit h₂ (branch_nonzero h₂ hi) k
    exact root_point M hi hr
  rw [map_sub,map_one,branch_choice hp e] at k
  have g : (-i)^2 = -1 := by rw [neg_sq,hi]
  obtain ⟨r,hr⟩ := root_unit h₂ (branch_nonzero h₂ g) (by
    rw [map_sub,map_neg,map_one]; exact not_not.mp k)
  exact root_point M g hr

theorem good_point (hp : p ≠ 2) (M : ℤ_[p]) (hM : PadicInt.toZMod M ≠ 0) :
    Soluble M := by
  have ne : M ≠ 0 := by rintro rfl; exact hM (map_zero _)
  by_cases s : IsSquare (PadicInt.toZMod M)
  · obtain ⟨r,hr⟩ := root_unit hp hM s
    exact split_point hr
  by_cases t : IsSquare (-1:ZMod p)
  · obtain ⟨i,hi⟩ := root_unit hp (a := -1) (by simp) (by simpa using t)
    have ni := branch_nonzero hp hi
    by_cases k : IsSquare (PadicInt.toZMod (i-1))
    · obtain ⟨r,hr⟩ := root_unit hp ni k
      exact root_point M hi hr
    have n : PadicInt.toZMod (-(M*(i-1))) ≠ 0 := by
      rw [map_neg,map_mul]; exact neg_ne_zero.mpr (mul_ne_zero hM ni)
    obtain ⟨r,hr⟩ := root_unit hp n (by
      rw [map_neg,map_mul,← neg_one_mul]; exact t.mul (nonsquare_mul s k))
    refine ⟨M*(i-1),M,0,r,r,⟨?_,?_⟩,by simp [Nonzero,ne]⟩
    · linear_combination M * hr
    · linear_combination M^2 * hi + M * hr
  · obtain ⟨r,hr⟩ := root_unit hp (a := -M) (by simpa using hM) (by
      rw [map_neg,← neg_one_mul]; exact nonsquare_mul t s)
    refine ⟨M,0,0,0,r,⟨by ring,?_⟩,by simp [Nonzero,ne]⟩
    linear_combination M * hr

theorem at_two {M : ℤ_[2]} (h : PadicInt.toZModPow 3 M = 1 ∨
    PadicInt.toZModPow 3 M = 5) : Soluble M := by
  rcases h with h|h
  · obtain ⟨r,e⟩ := Ternary.dyadic_one h
    exact split_point e
  · obtain ⟨s,hs⟩ := Ternary.dyadic_one (x := 5*M) (by rw [map_mul,map_ofNat,h]; decide)
    obtain ⟨t,ht⟩ := Ternary.dyadic_one (x := -3*M) (by
      rw [map_mul,map_neg,map_ofNat,h]; decide)
    have nz : M ≠ 0 := by
      intro e
      rw [e,map_zero] at h
      exact (by decide : (0 : ZMod (2^3)) ≠ 5) h
    refine ⟨-5*M,M,0,s,2*t,⟨?_,?_⟩,by simp [Nonzero,nz]⟩
    · linear_combination M*hs
    · linear_combination 4*M*ht

def Factors (L : List ℕ) : Prop := ∀ p ∈ L, p.Prime ∧ p % 8 = 5

theorem residue {L : List ℕ} (h : Factors L) :
    L.prod % 8 = 1 ∨ L.prod % 8 = 5 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have hp := (h p List.mem_cons_self).2
    rw [List.prod_cons,Nat.mul_mod,hp]
    rcases ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) with e|e <;> rw [e] <;> decide

theorem Factors.mem {L : List ℕ} (h : Factors L) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a L ih =>
    rw [List.prod_cons,hq.dvd_mul] at hd
    rcases hd with g|g
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (h _ List.mem_cons_self).1).mp g))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) g)

theorem everywhere {L : List ℕ} (h : Factors L) (p : ℕ) [Fact p.Prime] :
    Soluble (L.prod : ℤ_[p]) := by
  have pp : p.Prime := Fact.out
  by_cases hp : p = 2
  · subst p
    apply at_two
    rw [map_natCast]
    have eq : (↑L.prod : ZMod (2^3)) = ↑(L.prod % 8) := by simp
    rw [eq]
    rcases residue h with e|e <;> rw [e] <;> decide
  by_cases hd : p ∣ L.prod
  · exact ramified_point (h _ (h.mem pp hd)).2 _
  apply good_point hp
  rwa [map_natCast,Ne,ZMod.natCast_eq_zero_iff]

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
