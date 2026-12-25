import TwistCompatibility.Elliptic.Mixed.Localization
import TwistCompatibility.Elliptic.Mixed.SquareLift

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Obstruction

open Module Finset

def A : ℕ := 4849847
def D := A^2 - 4*1
abbrev I := Fin 11
abbrev V := I → F
def primes : I → ℕ := ![3,5,7,11,13,17,19,23,37,41,139]

theorem factors :
    A^2 = D+4 ∧ D = 3*5*7*11*13*17*19*23*37*41*139 ∧ D % 8 = 5 ∧
    D = ∏ j, primes j := by
  decide +kernel

theorem prime_list : ∀ j, (primes j).Prime ∧ primes j ≠ 2 := by decide +kernel

theorem distinct : Function.Injective primes := by
  exact fun i j => (by decide +kernel : ∀ i j, primes i = primes j → i = j) i j

theorem dvd_D (j : I) : primes j ∣ D := by
  rw [factors.2.2.2]
  exact dvd_prod_of_mem _ (mem_univ j)

/-- Representatives of positive rational classes supported on the discriminant. -/
def N (x : V) := ∏ j, primes j ^ (x j).val

theorem N_pos (x : V) : 0 < N x :=
  prod_pos fun j _ => pow_pos (prime_list j).1.pos _

theorem exponent (x : V) (i : I) : (N x).factorization (primes i) = (x i).val := by
  rw [N,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime_list j).1.ne_zero),
    sum_eq_single i]
  · rw [Nat.factorization_pow,Finsupp.smul_apply,(prime_list i).1.factorization_self,
      smul_eq_mul,mul_one]
  · intro j _ h
    rw [Nat.factorization_pow,Finsupp.smul_apply,(prime_list j).1.factorization,
      Finsupp.single_eq_of_ne (fun he => h.symm (distinct he)),smul_zero]
  · simp

theorem complementary (x : V) : N x * N (1+x) = D := by
  rw [N,N,← prod_mul_distrib,factors.2.2.2]
  refine prod_congr rfl fun i _ => ?_
  have ht : ∀ a : F, a.val + (1+a).val = 1 := by decide +kernel
  rw [← pow_add, Pi.add_apply, Pi.one_apply,ht,pow_one]

theorem squarefree_D : Squarefree D := by
  have hn : N 1 = D := by simpa [show N 0 = 1 by simp [N]] using complementary 0
  rw [← hn,N]
  simp only [Pi.one_apply,ZMod.val_one,pow_one]
  rw [Nat.squarefree_iff_factorization_le_one (prod_ne_zero_iff.mpr fun i _ =>
    (prime_list i).1.ne_zero)]
  intro p
  by_cases he : ∃ i, p = primes i
  · obtain ⟨i,rfl⟩ := he
    simpa only [N,Pi.one_apply,ZMod.val_one,pow_one] using (exponent 1 i).le
  rw [Nat.factorization_prod_apply (fun j _ => (prime_list j).1.ne_zero),sum_eq_zero]
  · exact Nat.zero_le _
  intro i _
  rw [(prime_list i).1.factorization,Finsupp.single_eq_of_ne (fun h => he ⟨i,h⟩)]

/-- Generator coordinates of the four odd units modulo eight. -/
def residue (u : F × F) : ZMod 8 := 3^u.1.val * 5^u.2.val
def code (n : ℕ) : F × F :=
  if n % 8 = 1 then (0,0) else if n % 8 = 3 then (1,0) else
  if n % 8 = 5 then (0,1) else (1,1)

theorem multiplicative : ∀ u v, residue (u+v) = residue u * residue v := by decide +kernel

def reduction : V →ₗ[F] F × F where
  toFun x := ∑ j, x j • code (primes j)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [smul_sum,mul_smul]

theorem reduction_eq (x : V) : residue (reduction x) = (N x : ZMod 8) := by
  have e (s : Finset I) :
      residue (∑ j ∈ s, x j • code (primes j)) = ((∏ j ∈ s, primes j ^ (x j).val : ℕ) : ZMod 8) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,prod_empty]; decide +kernel
    | @insert a s ha ih =>
      have check : ∀ (a : I) (b : F),
          residue (b • code (primes a)) = ((primes a ^ b.val : ℕ) : ZMod 8) := by decide +kernel
      rw [sum_insert ha,prod_insert ha,multiplicative,ih,check,Nat.cast_mul]
  exact e univ

def W := LinearMap.ker reduction

theorem square_criterion (x : V) : x ∈ W ↔ N x % 8 = 1 := by
  change reduction x = 0 ↔ _
  have ht : ∀ u, u = 0 ↔ (residue u).val = 1 := by decide +kernel
  rw [ht,reduction_eq,ZMod.val_natCast]

theorem dyadic_squares (x : W) : ∃ z : ℚ_[2], z^2 = (N x : ℚ_[2]) :=
  square_mod_eight ((square_criterion x).mp x.property)

theorem kernel_dimension : finrank F W = 9 := by
  have hs : Function.Surjective reduction := by
    intro a
    refine ⟨fun j => if j = 0 then a.1 else if j = 1 then a.2 else 0,?_⟩
    have check : ∀ a : F × F,
        (∑ j : I, (if j = 0 then a.1 else if j = 1 then a.2 else 0) • code (primes j)) = a := by
      decide +kernel
    exact check a
  have h := reduction.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_prod,finrank_self,
    finrank_pi,Fintype.card_fin] at h
  change 1+1 + finrank F W = 11 at h
  omega

theorem kernel_size : Nat.card W = 512 := by
  rw [Module.natCard_eq_pow_finrank (K := F),kernel_dimension,Nat.card_eq_fintype_card,ZMod.card]
  rfl

end TwistCompatibility.Elliptic.Mixed.Obstruction
