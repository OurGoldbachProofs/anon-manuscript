import CondensedDeep.Integral

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {p : ℕ} {A : Type} [AddCommGroup A]

/-- The value of a continuous map at the integer 1. -/
def initial (p : ℕ) (A : Type) [AddCommGroup A] : (Adic p ⟶ disc A) →+ A :=
  AddMonoidHom.mk' (fun f => coeff A (cokernel.π (radix (fun _ => p)) ≫ f) 0)
    (by intro f g; rw [Preadditive.comp_add, map_add (coeff A), Finsupp.add_apply])

lemma geometric (f : Adic p ⟶ disc A) (n : ℕ) :
    coeff A (cokernel.π (radix (fun _ => p)) ≫ f) n = p^n • initial p A f := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    have h := transpose_radix (fun _ => p) (cokernel.π (radix (fun _ => p)) ≫ f) n
    rw [← Category.assoc, cokernel.condition, zero_comp, map_zero (coeff A), Finsupp.zero_apply] at h
    rw [sub_eq_zero.mp h.symm, ih, pow_succ', mul_smul]

theorem initial_injective : Function.Injective (initial p A) := by
  intro f g h
  apply (cancel_epi (cokernel.π (radix (fun _ => p)))).mp
  apply coeff_injective
  apply Finsupp.ext
  intro i
  rw [geometric,geometric,h]

lemma initial_range (a : A) :
    a ∈ (initial p A).range ↔ ∃ n : ℕ, p^n • a = 0 := by
  constructor
  · rintro ⟨f,rfl⟩
    let z := coeff A (cokernel.π (radix (fun _ => p)) ≫ f)
    let k := z.support.sup id
    refine ⟨k+1, ?_⟩
    rw [← geometric]
    by_contra h
    have hl : k+1 ≤ k := Finset.le_sup (s := z.support) (f := id) (Finsupp.mem_support_iff.mpr h)
    omega
  · rintro ⟨n,hn⟩
    have hfin : (Function.support (fun i : ℕ => p^i • a)).Finite := by
      apply (Set.finite_lt_nat n).subset
      intro i hi
      change i < n
      change p^i • a ≠ 0 at hi
      refine lt_of_not_ge (fun h => hi ?_)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
    obtain ⟨f,hf⟩ := coeff_surjective (Finsupp.ofSupportFinite _ hfin)
    have he (i : ℕ) : coeff A f i = p^i • a := by rw [hf]; rfl
    have hk : radix (fun _ => p) ≫ f = 0 := by
      apply coeff_injective
      apply Finsupp.ext
      intro i
      rw [transpose_radix, he, he, pow_succ', mul_smul, sub_self, map_zero (coeff A)]
      rfl
    refine ⟨cokernel.desc _ _ hk, ?_⟩
    change coeff A (cokernel.π _ ≫ cokernel.desc _ _ hk) 0 = _
    rw [cokernel.π_desc, he, pow_zero, one_smul]

def hom_killed {n : ℕ} (h : ∀ a : A, p^n • a = 0) :
    (Adic p ⟶ disc A) ≃+ A :=
  AddEquiv.ofBijective (initial p A) ⟨initial_injective,
    fun a => (initial_range a).mpr ⟨n, h a⟩⟩

def hom_prime_power (p n : ℕ) : (Adic p ⟶ disc (ZMod (p^n))) ≃+ ZMod (p^n) :=
  hom_killed (n := n) (fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

theorem hom_prime_to (h : Function.Injective (fun a : A => p • a)) :
    Subsingleton (Adic p ⟶ disc A) := by
  have hz (f : Adic p ⟶ disc A) : initial p A f = 0 := by
    obtain ⟨n,hn⟩ := (initial_range (initial p A f)).mp ⟨f,rfl⟩
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      exact ih (h (hn.trans (smul_zero p).symm))
  exact ⟨fun f g => initial_injective ((hz f).trans (hz g).symm)⟩

lemma ext_vanish_of_generators (hp : 2 ≤ p)
    (h : ∀ (i : ℕ) (a : A), reduced (w := fun _ => p) (fun _ => hp) A
        (Finsupp.single i a) = 0) :
    Subsingleton (Ext.{0} (Adic p) (disc A) 1) := by
  have hz (x : Ext.{0} (Adic p) (disc A) 1) : x = 0 := by
    obtain ⟨v,rfl⟩ := reduced_onto (w := fun _ => p) (fun _ => hp) x
    induction v using Finsupp.induction_linear with
    | zero => exact map_zero _
    | single i a => exact h i a
    | add u v hu hv => rw [map_add,hu,hv,add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem ext_killed (hp : 2 ≤ p) {n : ℕ} (h : ∀ a : A, p^n • a = 0) :
    Subsingleton (Ext.{0} (Adic p) (disc A) 1) := by
  apply ext_vanish_of_generators hp
  intro i a
  apply (reduced_exact _ _).mpr
  refine ⟨0, ?_⟩
  rw [Finsupp.single_zero, sub_zero]
  let w := fun _ : ℕ => p
  have hw : ∀ i, 2 ≤ w i := fun _ => hp
  let b := classes (tower_mono hw) A
  have hm (k : ℕ) : b (Finsupp.single i a) = b (Finsupp.single (i+k) (p^k • a)) := by
    induction k with
    | zero => rw [pow_zero,one_smul,Nat.add_zero]
    | succ k ih =>
      rw [ih, pow_succ', mul_smul]
      exact classes_move hw _ _
  change b (Finsupp.single i a) = 0
  rw [hm n, h, Finsupp.single_zero, map_zero]

theorem ext_divisible (hp : 2 ≤ p) (h : Function.Surjective (fun a : A => p • a)) :
    Subsingleton (Ext.{0} (Adic p) (disc A) 1) := by
  apply ext_vanish_of_generators hp
  intro i a
  let w := fun _ : ℕ => p
  have hw : ∀ i, 2 ≤ w i := fun _ => hp
  let b := classes (tower_mono hw) A
  apply (reduced_exact _ _).mpr
  simp only [map_sub, sub_eq_zero]
  change ∃ c, b (Finsupp.single i a) = b (Finsupp.single 0 c)
  induction i generalizing a with
  | zero => exact ⟨a,rfl⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := h a
    obtain ⟨v, hv⟩ := ih u
    refine ⟨v, ?_⟩
    rw [← hu]
    exact (classes_move hw i u).symm.trans hv

theorem ext_prime_power (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (Adic p) (disc (ZMod (p^n))) 1) :=
  ext_killed hp (n := n) (fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

theorem cross_prime {q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    Subsingleton (Adic p ⟶ disc (ZMod q)) ∧
      ∀ n : ℕ, Subsingleton (Ext.{0} (Adic p) (disc (ZMod q)) (n+1)) := by
  have h := (ZMod.isUnit_iff_coprime p q).mpr ((Nat.coprime_primes hp hq).mpr hpq)
  refine ⟨hom_prime_to ?_, ?_⟩
  · intro a b he
    apply h.mul_left_cancel
    simpa only [nsmul_eq_mul] using he
  · rintro (_|n)
    · apply ext_divisible hp.two_le
      intro a
      obtain ⟨u,hu⟩ := h
      refine ⟨↑u⁻¹ * a, ?_⟩
      change p • ((↑u⁻¹ : ZMod q) * a) = a
      rw [nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · exact presented_ext_high (radix_mono (w := fun _ => p) (fun _ => hp.two_le))
        (disc_solid _) n

end CondensedDeep
