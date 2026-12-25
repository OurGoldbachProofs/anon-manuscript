import CondensedDeepExt.CrtLocal
import CondensedDeepExt.Carry

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

variable {p q m : ℕ}

lemma primary_power (x : Primary p) : ∃ n : ℕ, p ^ n • x = 0 := by
  by_cases h : p = 0
  · subst p
    exact ⟨1, by rw [pow_one, zero_smul]⟩
  suffices ∀ y : Terms ℤ, ∃ n : ℕ, p ^ n • character (fun _ => p) y = 0 by
    obtain ⟨y, hy⟩ := x.2
    obtain ⟨n, hn⟩ := this y
    refine ⟨n, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hy, hn]
    rfl
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j, by rw [map_add, smul_add, pow_add, mul_comm, mul_smul, hi, smul_zero,
      zero_add, mul_comm, mul_smul, hj, smul_zero]⟩
  | single i a =>
    refine ⟨i, ?_⟩
    change p ^ i • modInteger (fraction (fun _ => p) (Finsupp.single i a)) = 0
    rw [← map_nsmul, fraction_single, place_power, nsmul_eq_mul, mul_div_cancel₀ _
      (by exact_mod_cast pow_ne_zero i h), modInteger_exact _]
    exact ⟨a, rfl⟩

lemma coprime_inverse (h : Nat.Coprime p q) (x : Primary q) :
    ∃ u : ℤ, u • (p • x) = x := by
  obtain ⟨i,hi⟩ := primary_power x
  obtain ⟨u,v,e⟩ := (h.pow_right i).isCoprime
  have hw := congrArg (fun z : ℤ => z • x) e
  rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,hi,smul_zero,add_zero,
    one_smul] at hw
  exact ⟨u,hw⟩

theorem primary_coprime (_hq : 2 ≤ q) (h : Nat.Coprime p q) :
    Function.Bijective (fun x : Primary q => p • x) := by
  constructor
  · intro x y he
    obtain ⟨u,hu⟩ := coprime_inverse h (x - y)
    change p • x = p • y at he
    rw [smul_sub,he,sub_self,smul_zero] at hu
    exact sub_eq_zero.mp hu.symm
  · intro x
    obtain ⟨u,hu⟩ := coprime_inverse h x
    exact ⟨u • x, (smul_comm p u x).trans hu⟩

theorem adic_coprime_iso (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    IsIso (p • 𝟙 (Adic q)) := by
  have e (T : LightProfinite.{0}) :
      Function.Bijective (fun x : LiquidNullSequence.Free T ⟶ Adic q => x ≫ (p • 𝟙 (Adic q))) := by
    simp only [Preadditive.comp_nsmul,Category.comp_id]
    exact Carry.cross_smul T p q hq h
  have hm : Mono (p • 𝟙 (Adic q)) := ⟨fun {Z} f g he => by
    apply hom_ext_freeSections
    intro T x
    apply (e T).injective
    dsimp only
    rw [Category.assoc,Category.assoc,he]⟩
  have he : Epi (p • 𝟙 (Adic q)) := ⟨fun {Z} f g hfg => by
    apply hom_ext_freeSections
    intro T x
    obtain ⟨y, rfl⟩ := (e T).surjective x
    rw [Category.assoc,Category.assoc,hfg]⟩
  exact isIso_of_mono_of_epi _

lemma local_coprime_iso (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    IsIso (p • 𝟙 (LocalField q)) :=
  scalar_sequence_iso (local_exact_h q) p (adic_coprime_iso hq h)
    (discrete_mul_iso (primary_coprime hq h))

theorem local_scalar_iso (hp : Nat.Prime p) (hm : m ≠ 0) :
    IsIso (m • 𝟙 (LocalField p)) := by
  induction m using Nat.recOnMul with
  | zero => exact False.elim (hm rfl)
  | one => rw [one_smul]; infer_instance
  | prime q hq =>
    by_cases h : q = p
    · rw [h]; exact local_mul_iso hp.two_le
    · exact local_coprime_iso hp.two_le ((Nat.coprime_primes hq hp).mpr h)
  | mul a b ha hb =>
    have hi := ha (left_ne_zero_of_mul hm)
    have hj := hb (right_ne_zero_of_mul hm)
    rw [show (a*b) • 𝟙 (LocalField p) = (a • 𝟙 _) ≫ (b • 𝟙 _) by
      rw [Preadditive.nsmul_comp, Category.id_comp, mul_smul]]
    infer_instance

end CondensedDeepExt
