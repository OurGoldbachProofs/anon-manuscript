import CondensedDeep.Compatible

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {p q : ℕ} {A : Type} [AddCommGroup A]

def Recurs (p : ℕ) (x y : Terms A) : Prop :=
  ∀ j, y (j+1) - p • y j = x j

lemma finite_solution (hp : 2 ≤ p) (h : Subsingleton (Ext.{0} (Adic p) (disc A) 1))
    (x : Terms A) : ∃ y, Recurs p x y := by
  have hd := radix_mono (w := fun _ => p) (fun _ => hp)
  obtain ⟨g,hg⟩ := (classes_ker hd x).mp (h.elim _ _)
  refine ⟨coeff A g, fun j => ?_⟩
  rw [← transpose_radix (w := fun _ => p), hg]

lemma nil_solution (hp : 2 ≤ p) {n : ℕ} (h : ∀ a : A, p^n • a = 0)
    (x : Terms A) : ∃ y, Recurs p x y ∧ y 0 = 0 := by
  obtain ⟨y,hy⟩ := finite_solution hp (ext_killed hp h) x
  obtain ⟨f,hf⟩ := (initial_range (p := p) (y 0)).mpr ⟨_,h _⟩
  let z := coeff A (cokernel.π (radix (fun _ => p)) ≫ f)
  have hz (j : ℕ) : z j = p^j • y 0 := (geometric f j).trans (by rw [hf])
  refine ⟨y - z,fun j => ?_,by rw [Finsupp.sub_apply,hz,pow_zero,one_smul,sub_self]⟩
  rw [Finsupp.sub_apply, Finsupp.sub_apply, smul_sub, hz, hz, pow_succ', mul_smul, ← hy j]
  abel

lemma unique_nil {x y z : Terms A} (hy : Recurs p x y) (hz : Recurs p x z)
    (h : y 0 = z 0) : y = z := by
  apply Finsupp.ext
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [sub_eq_iff_eq_add.mp (hy j), sub_eq_iff_eq_add.mp (hz j), ih]

lemma unique_unit (h : Function.Injective (fun a : A => p • a))
    {x y z : Terms A} (hy : Recurs p x y) (hz : Recurs p x z) : y = z := by
  apply Finsupp.ext
  intro i
  by_contra hn
  have hs (j : ℕ) : y (i+j) ≠ z (i+j) := by
    induction j with
    | zero => exact hn
    | succ j ih =>
      rw [← Nat.add_assoc, sub_eq_iff_eq_add.mp (hy _), sub_eq_iff_eq_add.mp (hz _)]
      exact fun he => ih (h (add_left_cancel he))
  let k := y.support.sup id + z.support.sup id + 1
  have hn₁ : y (i+k) = 0 := by
    by_contra he
    have hle : i+k ≤ y.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr he)
    unfold k at hle; omega
  have hn₂ : z (i+k) = 0 := by
    by_contra he
    have hle : i+k ≤ z.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr he)
    unfold k at hle; omega
  exact hs k (hn₁.trans hn₂.symm)

variable {w : ℕ → ℕ}

lemma recurs_reduce {x y : Rows w} (hx : coherent x) (i : ℕ) (hy : Recurs p (x (i+1)) (y (i+1))) :
    Recurs p (x i) (Finsupp.mapRange (transition w i) (map_zero _) (y (i+1))) := by
  intro j
  rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← map_nsmul, ← map_sub, hy, hx]

lemma level_annihilated (p i : ℕ) (a : Level (fun _ => p) i) : p^i • a = 0 := by
  rw [← place_power p i, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem adic_self_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (Adic p) (Adic p) (n+1)) := by
  have hw : ∀ i, 2 ≤ (fun _ : ℕ => p) i := fun _ => hp
  cases n with
  | succ n => exact ext_adic_ge_two hp (completion_solid hw) n
  | zero =>
    refine lift_rows hw p ?_ hp
    intro x hx
    choose y hy hz using (fun i => nil_solution hp (level_annihilated p i) (x i))
    refine ⟨y, ?_, hy⟩
    intro i j
    have he := unique_nil (recurs_reduce (y := y) hx i (hy (i+1))) (hy i) (by
      rw [Finsupp.mapRange_apply, hz, map_zero, hz])
    exact DFunLike.congr_fun he j

lemma bijective_coprime (h : Nat.Coprime p q) (i : ℕ) :
    Function.Bijective (fun a : Level (fun _ => q) i => p • a) := by
  have hu : IsUnit (p : Level (fun _ => q) i) := (ZMod.isUnit_iff_coprime _ _).mpr
    (by rw [place_power]; exact h.pow_right _)
  constructor
  · intro a b he
    apply hu.mul_left_cancel
    simpa only [nsmul_eq_mul] using he
  · intro a
    obtain ⟨u,hu⟩ := hu
    refine ⟨↑u⁻¹ * a, ?_⟩
    change p • ((↑u⁻¹ : Level (fun _ => q) i) * a) = a
    rw [nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

theorem adic_cross (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    Subsingleton (Adic p ⟶ Adic q) ∧
      ∀ n, Subsingleton (Ext.{0} (Adic p) (Adic q) (n+1)) := by
  have hw : ∀ i, 2 ≤ (fun _ : ℕ => q) i := fun _ => hq
  refine ⟨⟨fun _ _ => reduction_ext hw (fun i =>
    (hom_prime_to (bijective_coprime h i).injective).elim _ _)⟩, ?_⟩
  rintro (_|n)
  · refine lift_rows hw p ?_ hp
    intro x hx
    choose y hy using (fun i => finite_solution hp
      (ext_divisible hp (bijective_coprime h i).surjective) (x i))
    refine ⟨y, ?_, hy⟩
    intro i j
    exact DFunLike.congr_fun (unique_unit (bijective_coprime h i).injective
      (recurs_reduce (y := y) hx i (hy (i+1))) (hy i)) j
  · exact ext_adic_ge_two hp (completion_solid hw) n

end CondensedDeep
