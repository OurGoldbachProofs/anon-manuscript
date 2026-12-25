import TwistCompatibility.Elliptic.Mixed.Isogeny
import TwistCompatibility.Elliptic.Mixed.Embedding

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Obstruction

open Module Isogeny

theorem discriminant {k : Type} [Field k] : (D : k) = (A : k)^2 - 4 := by
  have h : (A : k)^2 = (D : k) + 4 := by
    simpa using congrArg (Nat.cast : ℕ → k) factors.1
  rw [h,add_sub_cancel_right]

variable {p : ℕ} [Fact p.Prime]

theorem odd_of_dvd (hp : p ∣ D) : p ≠ 2 := by
  rintro rfl
  exact (by decide +kernel : ¬ 2 ∣ D) hp

theorem smooth_target (hp : p ∣ D) (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    PadicInt.toZMod (2*((A:ℤ_[p])*(d:ℤ_[p]))) ≠ 0 ∧ PadicInt.toZMod ((D:ℤ_[p])*(d:ℤ_[p])^2) = 0 := by
  have ht : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
    exact odd_of_dvd hp
  have he := (ZMod.natCast_eq_zero_iff D p).mpr hp
  have ha : (A : ZMod p) ≠ 0 := by
    intro hz
    rw [discriminant,hz,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at he
    apply pow_ne_zero 2 ht
    rw [show (2:ZMod p)^2 = 4 by ring,he]
  rw [map_mul,map_ofNat,map_mul,map_natCast,map_intCast,map_mul,map_natCast,he,zero_mul]
  exact ⟨mul_ne_zero ht (mul_ne_zero ha hd),rfl⟩

theorem unit_image (hp : p ∣ D) (d : ℤ) (hd : (d : ZMod p) ≠ 0)
    (n : ℕ) (hu : ¬ p ∣ n) : kummer (A:ℚ_[p]) D d n := by
  obtain ⟨hc,he⟩ := smooth_target hp d hd
  have ht : PadicInt.toZMod (n : ℤ_[p]) ≠ 0 := by
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hu
  have h := all_units (odd_of_dvd hp) _ _ _ hc he ht
  have h₂ : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by simpa using (PadicInt.coe_natCast (p := p) 2)
  rw [PadicInt.coe_mul,h₂,PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_intCast,
    PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_pow,PadicInt.coe_natCast] at h
  exact kernel_embedding _ _ _ _ discriminant h

theorem bad_odd_image (hp : p ∣ D) (d : ℤ) (hd : (d : ZMod p) ≠ 0) (x : V) :
    kummer (A:ℚ_[p]) D d (N x) := by
  by_cases h : p ∣ N x
  · have ht : ¬p ∣ N (1+x) := by
      intro h'
      apply (Nat.squarefree_iff_prime_squarefree.mp squarefree_D p Fact.out)
      rw [← complementary x]
      exact mul_dvd_mul h h'
    exact by_complement _ _ _ _ (N (1+x) : ℚ_[p]) (by exact_mod_cast complementary x)
      (by exact_mod_cast (N_pos (1+x)).ne') (unit_image hp d hd _ ht)
  exact unit_image hp d hd _ h

/-- Twists coprime to the odd bad primes. -/
def good (d : ℤ) := ∀ p : ℕ, p.Prime → p ∣ D → (d : ZMod p) ≠ 0

theorem signed_good (q : ℕ) (hq : q.Prime) (hd : ¬q ∣ D) :
    good q ∧ good (-(q:ℤ)) := by
  have h : good q := by
    intro p hp hpd
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp hq]
    exact fun e => hd (e ▸ hpd)
  exact ⟨h,fun p hp hpd => by rw [Int.cast_neg]; exact neg_ne_zero.mpr (h p hp hpd)⟩

/-- Old tests on a positive supported rational representative. -/
def passes (d : ℤ) (x : V) : Prop :=
  (∀ p : ℕ, p.Prime → ¬p ∣ D → ¬p ∣ N x) ∧
  kummer (A:ℝ) D d (N x) ∧ kummer (A:ℚ_[2]) D d (N x) ∧
  ∀ (p : ℕ) [Fact p.Prime], p ∣ D → kummer (A:ℚ_[p]) D d (N x)

theorem local_tests (d : ℤ) (hd : good d) (x : W) : passes d x := by
  refine ⟨fun p _ h hp => h (dvd_trans hp ⟨_,(complementary x.val).symm⟩),?_,?_,?_⟩
  · exact Or.inl ((Real.isSquare_iff.mpr (show (0:ℝ) ≤ N x by positivity)).map
      (algebraMap ℝ (Ext (D:ℝ))))
  · obtain ⟨z,hz⟩ := dyadic_squares x
    exact Or.inl (((isSquare_iff_exists_sq _).mpr ⟨z,hz.symm⟩).map
      (algebraMap ℚ_[2] (Ext (D:ℚ_[2]))))
  intro p h hp
  exact bad_odd_image hp d (hd p h.out hp) x

theorem nine_classes (d : ℤ) (hd : good d) :
    finrank F (LinearMap.range embedding) = 9 ∧
      ∀ c ∈ LinearMap.range embedding, ∃ x : V, line.mkQ x = c ∧ passes d x := by
  constructor
  · rw [LinearMap.finrank_range_of_inj embedding_injective,kernel_dimension]
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,rfl,local_tests d hd x⟩

/-- Any full candidate space containing the old locally soluble classes
has dimension at least nine. The map j identifies their square classes. -/
theorem lower_bound {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {B S : Submodule F U} {split : Bool} (L : Localization B S P split)
    (d : ℤ) (hd : good d) (j : Classes →ₗ[F] U) (hj : Function.Injective j)
    (hold : ∀ x, passes d x → j (line.mkQ x) ∈ B) :
    9 ≤ finrank F B ∧ 8 ≤ s S := by
  obtain ⟨he,hp⟩ := nine_classes d hd
  let g := j.comp (LinearMap.range embedding).subtype
  have h (x : LinearMap.range embedding) : g x ∈ B := by
    obtain ⟨y,hy,ht⟩ := hp _ x.property
    change j x.val ∈ B
    rw [← hy]
    exact hold y ht
  have hi : Function.Injective (g.codRestrict B h) :=
    fun _ _ eq => Subtype.ext (hj (congrArg Subtype.val eq))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [he] at hb
  have hs := obstruction L
  exact ⟨hb,by omega⟩

end TwistCompatibility.Elliptic.Mixed.Obstruction
