import TwistCompatibility.Elliptic.Application

noncomputable section
namespace TwistCompatibility.Elliptic.Normalized

theorem exactPart (x q : ℕ) (hx : x ≠ 0) :
    q ^ x.factorization q * (x.primeFactorsList.filter (· != q)).prod = x := by
  have h := (List.filter_append_perm (fun y => decide (y=q)) x.primeFactorsList).prod_eq
  rw [List.prod_append,List.filter_eq,List.prod_replicate,Nat.primeFactorsList_count_eq,
    Nat.prod_primeFactorsList hx] at h
  have he : (fun y : ℕ => !decide (y=q)) = (· != q) := by
    funext y
    by_cases hy : y = q <;> simp [hy]
  rw [he] at h
  exact h

theorem decompose (x : ℕ) (hx : x ≠ 0) : 2 ^ x.factorization 2 * oddPart x = x :=
  exactPart x 2 hx

theorem unitSquare (n : ℕ) (hn : Odd n) : n * n % 8 = 1 := by
  have h := Nat.odd_iff.mp hn
  rw [Nat.mul_mod]
  rcases (show n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 by omega) with h|h|h|h <;>
    rw [h]

namespace Curve

variable (E : Curve)

theorem parameters :
    E.profile.val / 56 = E.ν ∧ E.profile.val / 8 % 7 + 1 = E.t ∧
    2*(E.profile.val/2%4)+1 = E.u ∧ E.profile.val%2 = (if E.H < E.K then 1 else 0) := by
  have ht : 0 < E.t ∧ E.t ≤ 7 := ⟨(tail_valid _ (Nat.sub_pos_of_lt E.deeper)).1,
    (tail_valid _ (Nat.sub_pos_of_lt E.deeper)).2.1⟩
  have hu : E.u < 8 := Nat.mod_lt _ (by decide)
  have ho : E.u % 2 = 1 := by
    rw [u,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact Nat.odd_iff.mp ((part_odd E.H).mul (part_odd E.K))
  simp only [profile]
  split <;> omega

theorem ratio : E.u * oddPart E.K % 8 = oddPart E.H % 8 := by
  rw [u,Nat.mod_mul_mod,Nat.mul_assoc, Nat.mul_mod, unitSquare _ (part_odd E.K),mul_one,Nat.mod_mod]

theorem roots :
    ∃ a : ℕ, E.K = a^2 * 2^E.ν * oddPart E.K ∧
      E.H = a^2 * 2^E.ν * 2^(E.depth 2 - E.other 2) * oddPart E.H := by
  have h : E.K.factorization 2 = E.K.factorization 2 / 2 * 2 + E.ν := by
    unfold ν other
    omega
  refine ⟨2^(E.K.factorization 2/2),?_,?_⟩
  · rw [← pow_mul,← pow_add,← h,decompose _ E.Kpos]
  rw [← pow_mul,← pow_add,← h,← pow_add]
  have hh : E.K.factorization 2 + (E.depth 2 - E.other 2) = E.H.factorization 2 :=
    Nat.add_sub_of_le E.deeper.le
  rw [hh,decompose _ E.Hpos]

theorem supplementary (i : Fin E.places.card) :
    E.core.e i = Redei.symbol (-1) (E.p i) ∧ E.f i = Redei.symbol 2 (E.p i) := by
  have h := Nat.odd_iff.mpr ((E.prime_index i).1.eq_two_or_odd.resolve_left (E.prime_index i).2)
  exact ⟨(Redei.symbol_minus h).symm,(Redei.symbol_two h).symm⟩

end Curve
end TwistCompatibility.Elliptic.Normalized
