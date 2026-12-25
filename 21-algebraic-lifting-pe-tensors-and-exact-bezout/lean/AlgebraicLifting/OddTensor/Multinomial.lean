import AlgebraicLifting.OddTensor.SylowCriterion

/-!
A carry into place `k` is detected by adding the residues modulo `p ^ k`.
This convention also counts carries across more than one digit.
-/
namespace AlgebraicLifting.OddTensor

open Finset
variable {p : ℕ} {A : Type}

def NoCarry (p : ℕ) (s : Finset A) (ν : A → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → (∑ i ∈ s, ν i % p ^ k) < p ^ k

theorem lucas_nonvanishing (hp : p.Prime) (n a : ℕ) (ha : a ≤ n) :
    ¬p ∣ n.choose a ↔ ∀ k, a / p^k % p ≤ n / p^k % p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : n < p ^ n := Nat.lt_pow_self hp.one_lt
  have step (u v : ℕ) (hu : u < p) : ¬p ∣ u.choose v ↔ v ≤ u := by
    constructor
    · intro h
      by_contra! e
      exact h (by rw [Nat.choose_eq_zero_of_lt e]; exact dvd_zero _)
    intro hv h
    apply hu.not_ge
    rw [← hp.dvd_factorial,← Nat.choose_mul_factorial_mul_factorial hv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  rw [(Choose.lucas_theorem_nat hn (ha.trans_lt hn)).dvd_iff (dvd_refl p),
    hp.prime.dvd_finsetProd_iff, not_exists]
  constructor
  · intro h k
    by_cases hk : k < n
    · exact (step _ _ (Nat.mod_lt _ hp.pos)).mp (fun e => h k ⟨mem_range.mpr hk,e⟩)
    have hlt := hn.trans_le (Nat.pow_le_pow_right hp.pos (le_of_not_gt hk))
    simp [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (ha.trans_lt hlt)]
  · rintro h i ⟨_,hi⟩
    exact (step _ _ (Nat.mod_lt _ hp.pos)).mpr (h i) hi

theorem choose_not_dvd_iff (hp : p.Prime) (a b : ℕ) :
    ¬p ∣ (a + b).choose a ↔ ∀ k : ℕ, 0 < k → a % p ^ k + b % p ^ k < p ^ k := by
  rw [lucas_nonvanishing hp _ _ (Nat.le_add_right ..)]
  constructor
  · intro h k _
    have bound (i) : a % p^i ≤ (a+b) % p^i := by
      induction i with
      | zero => simp [Nat.mod_one]
      | succ i ih =>
        rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x := a+b)]
        exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h i))
    have hb := bound k
    rw [Nat.add_mod] at hb
    by_contra! hc
    have ha := Nat.mod_lt a (pow_pos hp.pos k)
    have hb' := Nat.mod_lt b (pow_pos hp.pos k)
    have hl : a % p^k + b % p^k - p^k < p^k := by omega
    rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt hl] at hb
    omega
  · intro h k
    have hb : a % p^(k+1) ≤ (a+b) % p^(k+1) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (h _ (Nat.succ_pos k))]
      exact Nat.le_add_right _ _
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x := a+b)] at hb
    by_contra! hc
    have hh : p^k * ((a+b) / p^k % p + 1) ≤ p^k * (a / p^k % p) :=
      Nat.mul_le_mul_left _ hc
    rw [Nat.mul_succ] at hh
    apply (not_lt_of_ge hb)
    calc
      _ < p^k + p^k * ((a+b) / p^k % p) := Nat.add_lt_add_right
        (Nat.mod_lt (a+b) (pow_pos hp.pos k)) _
      _ ≤ p^k * (a / p^k % p) := by rw [Nat.add_comm]; exact hh
      _ ≤ _ := Nat.le_add_left _ _

theorem residue_sum (s : Finset A) (ν : A → ℕ) {m : ℕ}
    (h : (∑ i ∈ s, ν i % m) < m) :
    (∑ i ∈ s, ν i) % m = ∑ i ∈ s, ν i % m := by
  have he : (∑ i ∈ s, ν i) ≡ (∑ i ∈ s, ν i % m) [MOD m] :=
    Nat.ModEq.sum (fun i _ => (Nat.mod_mod _ _).symm)
  exact Eq.trans he (Nat.mod_eq_of_lt h)

/-- Multinomial Lucas criterion, including zero parts and the empty sum. -/
theorem multinomial_not_dvd_iff (hp : p.Prime) (s : Finset A) (ν : A → ℕ) :
    ¬p ∣ Nat.multinomial s ν ↔ NoCarry p s ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Nat.multinomial_empty, hp.not_dvd_one, NoCarry, sum_empty, not_false_eq_true, true_iff]
    exact fun k _ => pow_pos hp.pos k
  | @insert a s ha ih =>
    rw [Nat.multinomial_insert ha, hp.dvd_mul, not_or, choose_not_dvd_iff hp, ih]
    constructor
    · rintro ⟨h, hs⟩ k hk
      rw [sum_insert ha, ← residue_sum s ν (hs k hk)]
      exact h k hk
    · intro h
      have hs (k : ℕ) (hk : 0 < k) : ν a % p ^ k + (∑ i ∈ s, ν i % p ^ k) < p ^ k :=
        by simpa only [sum_insert ha] using h k hk
      have hn : NoCarry p s ν :=
        fun k hk => lt_of_le_of_lt (Nat.le_add_left ..) (hs k hk)
      refine ⟨fun k hk => ?_, hn⟩
      rw [residue_sum s ν (hn k hk)]
      exact hs k hk


/-- In terms of individual digits, no column of the addition reaches the base. -/
theorem noCarry_iff_digits (p : ℕ) (s : Finset A) (ν : A → ℕ) :
    NoCarry p s ν ↔ ∀ k : ℕ, (∑ i ∈ s, ν i / p ^ k % p) < p := by
  have split (k : ℕ) :
      (∑ i ∈ s, ν i % p ^ (k+1)) =
        (∑ i ∈ s, ν i % p ^ k) + p ^ k * (∑ i ∈ s, ν i / p ^ k % p) := by
    simp only [pow_succ, Nat.mod_mul, sum_add_distrib, mul_sum]
  constructor
  · intro h k
    have h' := h (k+1) (Nat.succ_pos k)
    rw [split, pow_succ] at h'
    exact lt_of_mul_lt_mul_left' (lt_of_le_of_lt (Nat.le_add_left ..) h')
  · intro h k _
    suffices ∀ j : ℕ, (∑ i ∈ s, ν i % p ^ j) < p ^ j from this k
    intro j
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [split, pow_succ, add_comm]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (p ^ j) (h j))
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left ih _

theorem multinomial_not_dvd_iff_digits (hp : p.Prime) (s : Finset A) (ν : A → ℕ) :
    ¬p ∣ Nat.multinomial s ν ↔ ∀ k : ℕ, (∑ i ∈ s, ν i / p ^ k % p) < p :=
  (multinomial_not_dvd_iff hp s ν).trans (noCarry_iff_digits p s ν)

section Symmetric

open MulAction
variable {d : ℕ}

noncomputable def histogram (a : Fin d → A) (i : A) : ℕ := Nat.card {j // a j = i}

theorem histogram_sum [Fintype A] (a : Fin d → A) : ∑ i, histogram a i = d := by
  simpa only [histogram, Nat.card_sigma, Nat.card_fin] using Nat.card_congr (Equiv.sigmaFiberEquiv a)

/-- The stabilizer in the full symmetric group permutes each letter fiber independently. -/
theorem wordClass_card [Fintype A] (a : Fin d → A) :
    (wordClass a).ncard = Nat.multinomial univ (histogram a) := by
  let G : Subgroup (Equiv.Perm (Fin d)) := ⊤
  let := wordAction G A
  have horb : orbit G a = wordClass a := by
    ext b
    change b ∈ wordOrbit G a ↔ ∃ g : Equiv.Perm (Fin d), a ∘ g = b
    rw [mem_wordOrbit]
    exact ⟨fun ⟨g, hg⟩ => ⟨g.val, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, Subgroup.mem_top _⟩, hg⟩⟩
  let H := stabilizer G a
  let F := fun i => {j // a j = i}
  let f : H → ∀ i, Equiv.Perm (F i) := fun g i =>
    Equiv.Perm.subtypePerm g.val.val.symm (p := fun j => a j = i) (fun j =>
      iff_of_eq (congrArg (· = i) (congrFun (show a ∘ g.val.val.symm = a from g.property) j)))
  have hf : Function.Bijective f := by
    constructor
    · intro g h e
      apply Subtype.ext
      apply Subtype.ext
      apply inv_injective
      apply Equiv.ext
      intro j
      exact congrArg Subtype.val (congrArg (fun u : Equiv.Perm (F (a j)) => u ⟨j, rfl⟩)
        (congrFun e (a j)))
    · intro q
      let u := (Equiv.sigmaFiberEquiv a).permCongr (Equiv.sigmaCongrRight q)
      have hu (j : Fin d) : u j = (q (a j) ⟨j, rfl⟩).val := rfl
      have h : (⟨u.symm, Subgroup.mem_top _⟩ : G) ∈ H :=
        show a ∘ u = a from funext fun j => (q (a j) ⟨j, rfl⟩).property
      refine ⟨⟨_, h⟩, funext fun i => ?_⟩
      apply Equiv.ext
      rintro ⟨j, hj⟩
      apply Subtype.ext
      subst i
      exact hu j
  have he : Nat.card H = ∏ i, (histogram a i).factorial := by
    rw [Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_pi]
    exact prod_congr rfl (fun i _ => Nat.card_perm)
  have hc := H.card_mul_index
  rw [he, show H = stabilizer G a from rfl, index_stabilizer, horb,
    show G = ⊤ from rfl, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hc
  have h := Nat.multinomial_spec univ (histogram a)
  rw [histogram_sum] at h
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun i _ => Nat.factorial_pos _) (hc.trans h.symm)

theorem symmetric_orbit_not_dvd_iff [Fintype A] (hp : p.Prime) (a : Fin d → A) :
    ¬p ∣ (wordClass a).ncard ↔ NoCarry p univ (histogram a) := by
  rw [wordClass_card, multinomial_not_dvd_iff hp]

end Symmetric
end AlgebraicLifting.OddTensor
