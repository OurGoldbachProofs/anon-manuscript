import AllGenusPrimeTwist.GlobalLocalization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Nonemptiness at arbitrary height is independent of any error estimate. -/
namespace AllGenusPrimeTwist.PrimeClasses
open Local Finset
variable {m g N : ℕ} {p : Fin m → ℕ}

def dyadic (a : Tag m) : ℕ :=
  if a.branch.1 then 7 - 2*a.branch.2.val else 2*a.branch.2.val+1

theorem dyadic_coprime (a : Tag m) : (dyadic a).Coprime 8 := by
  have h : ¬ 2 ∣ dyadic a := by
    unfold dyadic
    split <;> omega
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 3).symm

theorem dyadic_signed (a : Tag m) (q : ℕ) (h : q ≡ dyadic a [MOD 8]) :
    signed a q % 8 = (2 * (a.branch.2.val : ℤ) + 1) := by
  change q % 8 = dyadic a % 8 at h
  unfold dyadic at h
  unfold signed
  split <;> split at h <;> first | contradiction | omega

theorem residue (a : Tag m) (i : Fin m) (hp : (p i).Prime) (ho : p i ≠ 2) :
    ∃ t : ℕ, t.Coprime (p i) ∧ ∀ q : ℕ, q ≡ t [MOD p i] →
      (i ∈ a.flips ↔ ¬ IsSquare (signed a q : ZMod (p i))) := by
  let _ : Fact (Nat.Prime (p i)) := ⟨hp⟩
  have ex : ∃ v : ZMod (p i), v ≠ 0 ∧ (i ∈ a.flips ↔ ¬ IsSquare v) := by
    by_cases hh : i ∈ a.flips
    · obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F := ZMod (p i))
        (by rw [ZMod.ringChar_zmod_n]; exact ho)
      exact ⟨v,fun e => hv (e.symm ▸ IsSquare.zero),iff_of_true hh hv⟩
    exact ⟨1,one_ne_zero,iff_of_false hh (not_not.mpr IsSquare.one)⟩
  obtain ⟨v,hv,hh⟩ := ex
  let u := if a.branch.1 then -v else v
  have hu : u ≠ 0 := by unfold u; split <;> simp [hv]
  refine ⟨u.val, (hp.coprime_iff_not_dvd.mpr ?_).symm, fun q e => ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hu
  have eq := (ZMod.natCast_eq_natCast_iff q u.val (p i)).mpr e
  rw [ZMod.natCast_zmod_val] at eq
  have es : (signed a q : ZMod (p i)) = v := by
    unfold signed
    split <;> rename_i h <;> simp [eq,u,h]
  rwa [es]

theorem arbitrary_height (hp : ∀ i, (p i).Prime) (ho : ∀ i, p i ≠ 2)
    (hi : Function.Injective p) (hn : 1 ≤ N) (a : Tag m) (B : ℕ) :
    ∃ q > B, inClass N p a q := by
  choose t ht he using fun i => residue a i (hp i) (ho i)
  have pair : (↑(univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Function.onFun Nat.Coprime p) := by
    intro i _ j _ h
    simpa using Nat.coprime_pow_primes 1 1 (hp i) (hp j) (hi.ne h)
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset t p univ (fun i _ => (hp i).ne_zero) pair
  let P := ∏ i, p i
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero)
  have cop : Nat.Coprime 8 P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    simpa using Nat.coprime_pow_primes 3 1 Nat.prime_two (hp i) (Ne.symm (ho i))
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder cop (dyadic a) x
  have atOdd (i) : y ≡ t i [MOD p i] :=
    (hy'.of_dvd (dvd_prod_of_mem p (mem_univ i))).trans (hx i (mem_univ i))
  have hunit : Nat.Coprime y (8*P) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · have h : ¬ 2 ∣ y := fun h => (Nat.prime_two.coprime_iff_not_dvd.mp
        ((dyadic_coprime a).symm.of_dvd_left (by decide))) ((hy.dvd_iff (by decide)).mp h)
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 3).symm
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact ((hp i).coprime_iff_not_dvd.mpr (fun h =>
      (hp i).coprime_iff_not_dvd.mp (ht i).symm (((atOdd i).dvd_iff dvd_rfl).mp h))).symm
  obtain ⟨q,hq,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*N)
    (mul_ne_zero (by decide) hP) hunit
  refine ⟨q,by omega,pr,pr.coprime_iff_not_dvd.mpr ?_,
    dyadic_signed a q ((eq.of_dvd (dvd_mul_right _ _)).trans hy), fun i => ?_⟩
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  exact he i q ((eq.of_dvd ((dvd_prod_of_mem p (mem_univ i)).trans
    (dvd_mul_left P 8))).trans (atOdd i))

variable {M : Model g m}

theorem realized (hp : ∀ i, (p i).Prime) (ho : ∀ i, p i ≠ 2)
    (hi : Function.Injective p) (hn : 1 ≤ N)
    (L : ∀ a : Tag m, ℕ → Localization.Chart M a)
    (iso : ∀ a q, inClass N p a q → Localization.Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Localization.Ramified (L a q))
    (r : ℕ) (hr : r ≤ 1) :
    certified M r ↔ ∃ a : Tag m, ∀ B : ℕ, ∃ q > B, inClass N p a q ∧
      Module.finrank Block.F (Localization.kernel (L a q)) = 2*g + r := by
  rw [exact_test _ _ hr]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun B => ?_⟩
    obtain ⟨q,hq,h⟩ := arbitrary_height hp ho hi hn a B
    exact ⟨q,hq,h,by rw [Localization.reduction _ (iso a q h) (ram a q h),ha]⟩
  rintro ⟨a,ha⟩
  obtain ⟨q,_,h,e⟩ := ha 0
  rw [Localization.reduction _ (iso a q h) (ram a q h)] at e
  exact ⟨a,Nat.add_left_cancel e⟩

end AllGenusPrimeTwist.PrimeClasses
