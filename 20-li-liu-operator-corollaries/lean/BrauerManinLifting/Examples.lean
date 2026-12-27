import BrauerManinLifting.Coupling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Examples

/-- Balanced intervals keep the proof reduction depth logarithmic. -/
def block (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | k+1, a => block n k a && block n k (a+2^k)

theorem sound (n k a : ℕ) (ok : block n k a = true) (m : ℕ)
    (l : a ≤ m) (r : m < a+2^k) : ¬ m ∣ n := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at r
    have e : m = a := by omega
    subst m
    simpa [block,Nat.dvd_iff_mod_eq_zero] using ok
  | succ k ih =>
    rw [block,Bool.and_eq_true] at ok
    rw [pow_succ] at r
    by_cases h : m < a + 2^k
    · exact ih a ok.1 l h
    exact ih _ ok.2 (by omega) (by omega)

theorem checked (p k : ℕ) (l : 2 ≤ p) (hi : p < (2+2^k)^2)
    (ok : block p k 2 = true) : p.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨l,fun m ml mr => sound p k 2 ok m ml
    (lt_of_le_of_lt mr (Nat.sqrt_lt'.mpr hi))⟩

set_option maxHeartbeats 1600000 in
theorem base_prime : Nat.Prime 9840833 :=
  checked _ 12 (by decide) (by decide) (by decide +kernel)

theorem moving_primes : Nat.Prime 1913 ∧ Nat.Prime 2393 ∧ Nat.Prime 3137 :=
  ⟨checked _ 6 (by decide) (by decide) (by decide +kernel),
   checked _ 6 (by decide) (by decide) (by decide +kernel),
   checked _ 6 (by decide) (by decide) (by decide +kernel)⟩

theorem windows :
    1600 < 1913 ∧ 1913 < 2393 ∧ 2393 < 3137 ∧ 3137 ≤ 3200 ∧
    3137^2 < 9840833 ∧ 9840833*1913 = 18825513529 ∧
    9840833*1913*2393 = 45049453874897 ∧
    9840833*1913*2393*3137 = 141320136805551889 := by decide

theorem prefixes (S : Finset ℕ)
    (h : S = {9840833,1913} ∨ S = {9840833,1913,2393} ∨
      S = {9840833,1913,2393,3137}) :
    let m := ∏ p ∈ S, p
    Surface.tables m 0 1 (fun _ => 0) ∧
    (∀ a b f, Surface.tables m a b f → a+b+∑ p ∈ S, f p ≠ 0) ∧
    Nat.card ↥(Coupling.star ↥S 0) = 1 ∧ Nat.card ↥(Coupling.star ↥S 1) = 2 := by
  apply Coupling.simultaneous
  intro p hp
  have g : p = 9840833 ∨ p = 1913 ∨ p = 2393 ∨ p = 3137 := by
    rcases h with rfl|rfl|rfl <;> simp at hp <;> tauto
  rcases g with rfl|rfl|rfl|rfl
  · exact ⟨base_prime,by decide⟩
  · exact ⟨moving_primes.1,by decide⟩
  · exact ⟨moving_primes.2.1,by decide⟩
  exact ⟨moving_primes.2.2,by decide⟩

theorem conductor_primes :
    Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 7 ∧ Nat.Prime 181 ∧ Nat.Prime 433 ∧
    Nat.Prime 53353 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  exact checked _ 8 (by decide) (by decide) (by decide +kernel)

/-- Homogeneous branch equation after one coordinate has been fixed
to zero modulo the diagonal relation. -/
def normalized (degrees : List ℕ) (bits : List (ZMod 2)) : Prop :=
  bits.length = degrees.length ∧
  ((List.zipWith (fun n b => (n : ZMod 2)*b) degrees bits).sum = 0) ∧
  bits.head? = some 0

theorem irreducible (n : ℕ) (b : List (ZMod 2)) (h : normalized [n] b) : b = [0] := by
  rcases b with _|⟨x,_|⟨y,l⟩⟩ <;> simp [normalized] at h
  rw [h.2]

theorem cubic (x y : ZMod 2) (h : normalized [3,1] [x,y]) : x = 0 ∧ y = 0 := by
  unfold normalized at h
  revert x y
  decide

theorem insufficient_projection :
    (∀ a b : ZMod 2, a ≠ 0 ∨ b ≠ 0 →
      ∀ c : ZMod 2, ∃ x y : ZMod 2, (x ≠ 0 ∨ y ≠ 0) ∧ a*x+b*y = c) ∧
    ¬ ((0 : ZMod 2) ≠ 0 ∨ (0 : ZMod 2) ≠ 0) := by decide

end Examples

end BrauerManinLifting
