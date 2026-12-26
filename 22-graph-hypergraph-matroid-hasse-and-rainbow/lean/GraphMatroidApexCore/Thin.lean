import GraphMatroidApexCore.Orbit

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable {C : Cover p G Q} {S : Support Q}

theorem swept [Finite Q] (n : Nat.card Q = p^3) (f : Layer C S) (x a b y : Q)
    (step : ∀ t, S x t → S x (a*t*b⁻¹)) (hy : S x y) (move : a*y*b⁻¹ ≠ y)
    (w : Q) (hw : S x w) : ∃ i : ℕ, a^i*y*(b^i)⁻¹ = w := by
  let u (i : ℕ) := a^i*y*(b^i)⁻¹
  have he (i : ℕ) : u (i+1) = a*u i*b⁻¹ := by simp [u,pow_succ',mul_assoc]
  have h (i : ℕ) : S x (u i) := by
    induction i with
    | zero => simpa [u] using hy
    | succ i ih => rw [he]; exact step _ ih
  have diff (i j : Fin p) (lt : i < j) (eq : u i = u j) : False := by
    have v : i.val < j.val := lt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le v.le
    have nd : ¬p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have q : a^k = (y*b*y⁻¹)^k := by
      rw [conj_pow]
      have hh : a^k*y*(b^k)⁻¹ = y := by
        apply mul_left_cancel (a:=a^i.val)
        apply mul_right_cancel (b:=(b^i.val)⁻¹)
        simpa [u,hk,pow_add,mul_assoc] using eq.symm
      rw [mul_inv_eq_iff_eq_mul] at hh
      exact (eq_mul_inv_iff_mul_eq.mpr hh)
    have d : a = y*b*y⁻¹ := ((IsPGroup.of_card n).powEquiv' nd).injective q
    exact move (by simp [d,mul_assoc])
  let m (i : Fin p) : {t // S x t} := ⟨_,h i⟩
  have hi : Injective m := by
    intro i j e
    rcases lt_trichotomy i j with t|t|t
    · exact (diff i j t (congrArg Subtype.val e)).elim
    · exact t
    · exact (diff j i t (congrArg Subtype.val e.symm)).elim
  obtain ⟨i,ei⟩ := (hi.bijective_of_nat_card_le (by simpa using thin f x)).surjective ⟨w,hw⟩
  exact ⟨i,congrArg Subtype.val ei⟩

theorem periodicNine [Finite G] [Finite Q] (hp : 3 ≤ p) (n : Nat.card Q = p^3)
    (f : Layer C S) (h : ¬Rigid S) : p^9 ∣ Nat.card (Layer C S) := by
  unfold Rigid at h
  push Not at h
  obtain ⟨a,ha,ne⟩ := h
  have all (x y w : Q) (e : S x y) (e' : S x w) :
      ∃ i : ℕ, y*a^i = w := by
    simpa using swept n f x 1 a⁻¹ y (by simpa using ha x) e (by simpa) w e'
  have small : orderOf a ≤ p := by
    obtain ⟨y,hy⟩ := hasRow f 1
    have t (i : ℕ) : S 1 (y*a^i) := by
      induction i with
      | zero => simpa using hy
      | succ i ih => rw [pow_succ,← mul_assoc]; exact ha _ _ ih
    let g : Fin (orderOf a) → {w // S 1 w} := fun i => ⟨_,t i⟩
    have hi : Injective g := by
      intro i j e
      have h' : y*a^i.val = y*a^j.val := congrArg Subtype.val e
      have d := pow_inj_mod.mp (mul_left_cancel h')
      rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at d
      exact Fin.ext d
    simpa using le_trans (Nat.card_le_card_of_injective g hi) (thin f 1)
  obtain ⟨B⟩ := colClass f (QuotientGroup.mk : Q → Q ⧸ zpowers a)
    QuotientGroup.mk_surjective (by
      intro x y w e e'
      obtain ⟨i,rfl⟩ := all x y w e e'
      rw [QuotientGroup.eq,inv_mul_cancel_left]
      exact pow_mem (mem_zpowers a) _)
  apply manyClasses C B
  have eq := (zpowers a).card_eq_card_quotient_mul_card_subgroup
  rw [n,Nat.card_zpowers] at eq
  apply le_trans (show 9 ≤ p^2 from Nat.pow_le_pow_left hp 2)
  apply le_of_mul_le_mul_right _ (NeZero.pos p)
  rw [← pow_succ,eq]
  exact Nat.mul_le_mul_left _ small

theorem regular [Finite G] [Finite Q] (hp : 3 ≤ p) (n : Nat.card Q = p^3)
    (C : Cover p G Q)
    (h : ∀ S, Layer C S → Few S → Rigid S → p^9 ∣ Nat.card (Bundle C S)) :
    p^9 ∣ Total G := by
  apply countByOrbit C
  intro S f
  by_cases hf : Few S
  · by_cases hr : Rigid S
    · exact h S f hf hr
    rw [bundleSize]
    exact dvd_mul_of_dvd_right (periodicNine hp n f hr) _
  rw [bundleSize]
  exact dvd_mul_of_dvd_right (pureNine f hf) _

end
end GraphMatroidApex
