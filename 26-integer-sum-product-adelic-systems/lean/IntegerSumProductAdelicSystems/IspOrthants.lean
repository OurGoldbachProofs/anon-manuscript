import IntegerSumProductAdelicSystems.IspDilation
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem support_cost (a H : ℕ) (ha : 0 < a) (hb : a ≤ H) :
    2 ^ a.primeFactors.card ≤ dmax H := by
  apply le_trans _ (divisor_le_dmax hb)
  rw [Nat.card_divisors ha.ne', ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.succ_le_succ (h₁.factorization_pos_of_dvd h₃ h₂)

theorem sign_choices {ι : Type*} [DecidableEq ι] (P X Y : Finset ι)
    (hs : X ∪ Y ⊆ P) (hd : Disjoint X Y) (M : ℕ) (hm : 2^(X ∪ Y).card ≤ M) :
    P.powerset.card ≤ M * (P.powerset.filter fun T => X ⊆ T ∧ Disjoint T Y).card := by
  have h : (P \ (X ∪ Y)).powerset.card ≤
      (P.powerset.filter fun T => X ⊆ T ∧ Disjoint T Y).card := by
    apply Finset.card_le_card_of_injOn (fun T => T ∪ X)
    · intro T ht
      have ht' := Finset.mem_powerset.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_right, ?_⟩
      · exact Finset.union_subset (ht'.trans Finset.sdiff_subset)
          (Finset.subset_union_left.trans hs)
      apply Finset.disjoint_left.mpr
      intro p hp hy
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_sdiff.mp (ht' h)).2 (Finset.mem_union_right _ hy)
      exact Finset.disjoint_left.mp hd h hy
    · intro T ht U hu he
      have hsub : ∀ V ∈ (P \ (X ∪ Y)).powerset, (V ∪ X) \ X = V := by
        intro V hv
        ext x
        have hn : x ∈ V → x ∉ X := fun hx h' =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hv hx)).2 (Finset.mem_union_left _ h')
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      exact (hsub T ht).symm.trans ((congrArg (· \ X) he).trans (hsub U hu))
  apply le_trans _ (Nat.mul_le_mul hm h)
  rw [Finset.card_powerset, Finset.card_powerset, Nat.mul_comm, ← pow_add,
    Finset.card_sdiff_add_card_eq_card hs]

theorem select_orthant {ι α : Type*} [DecidableEq ι] (S : Finset α) (P : Finset ι)
    (X Y : α → Finset ι) (M : ℕ)
    (hs : ∀ a ∈ S, X a ∪ Y a ⊆ P ∧ Disjoint (X a) (Y a) ∧ 2^(X a ∪ Y a).card ≤ M) :
    ∃ A : Finset α, A ⊆ S ∧ S.card ≤ M * A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, Disjoint (X a) (Y b) := by
  let valid := fun (a : α) (T : Finset ι) => X a ⊆ T ∧ Disjoint T (Y a)
  have hd : (∑ _T ∈ P.powerset, S.card) ≤
      ∑ T ∈ P.powerset, M * (S.filter fun a => valid a T).card := by
    calc
      _ = ∑ _a ∈ S, P.powerset.card := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ S, M * (P.powerset.filter (valid a)).card := by
        apply Finset.sum_le_sum
        intro a ha
        exact sign_choices P _ _ (hs a ha).1 (hs a ha).2.1 M (hs a ha).2.2
      _ = _ := by simp only [Finset.card_filter, Finset.mul_sum]; rw [Finset.sum_comm]
  obtain ⟨T,_,ht⟩ := Finset.exists_le_of_sum_le
    (show P.powerset.Nonempty from ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩) hd
  refine ⟨_, Finset.filter_subset _ _, ht, ?_⟩
  intro a ha b hb
  exact Disjoint.mono_left (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.2

theorem reduced_injection (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h₁ : a.Coprime b) (h₂ : c.Coprime d)
    (he : (a : ℚ) / b = (c : ℚ) / d) : a = c ∧ b = d := by
  have eq : a * d = c * b := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')
      (Nat.cast_ne_zero.mpr hd.ne')).mp he
  have he₁ : a = c := Nat.dvd_antisymm
    (h₁.dvd_of_dvd_mul_right ⟨d,eq.symm⟩) (h₂.dvd_of_dvd_mul_right ⟨b,eq⟩)
  rw [← he₁] at eq
  exact ⟨he₁, Nat.eq_of_mul_eq_mul_left ha eq.symm⟩

theorem orthant_products (A : Finset ℚ) (x y : ℚ → ℕ) (H : ℕ)
    (hs : ∀ a ∈ A, 0 < x a ∧ 0 < y a ∧ x a ≤ H ∧ y a ≤ H ∧ (x a : ℚ) / y a = a)
    (hc : ∀ a ∈ A, ∀ b ∈ A, Nat.Coprime (x a) (y b)) :
    A.card ^ 2 ≤ (dmax (H*H))^2 * (pairs A A (· * ·)).card := by
  let enc := fun z : ℚ × ℚ => (x z.1 * x z.2, y z.1 * y z.2)
  let out := fun u : ℕ × ℕ => (u.1 : ℚ) / u.2
  let B := (A ×ˢ A).image enc
  have hu : ∀ u ∈ B, 0 < u.1 ∧ 0 < u.2 ∧ u.1 ≤ H*H ∧ u.2 ≤ H*H ∧
      Nat.Coprime u.1 u.2 ∧ out u ∈ pairs A A (· * ·) := by
    intro u hu
    obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨xa,ya,ma,na,ea⟩ := hs a ha
    obtain ⟨xb,yb,mb,nb,eb⟩ := hs b hb
    refine ⟨Nat.mul_pos xa xb,Nat.mul_pos ya yb,Nat.mul_le_mul ma mb,Nat.mul_le_mul na nb,
      ((hc a ha a ha).mul_right (hc a ha b hb)).mul_left
      ((hc b hb a ha).mul_right (hc b hb b hb)),mem_pairs.mpr ⟨a,ha,b,hb,?_⟩⟩
    simp only [out, enc, Nat.cast_mul, ← div_mul_div_comm, ea,eb]
  have hb : B.card ≤ (pairs A A (· * ·)).card := by
    apply Finset.card_le_card_of_injOn out (fun u h => (hu u h).2.2.2.2.2)
    intro u h v k he
    obtain ⟨e,f⟩ := reduced_injection _ _ _ _ (hu u h).1 (hu u h).2.1 (hu v k).2.1
      (hu u h).2.2.2.2.1 (hu v k).2.2.2.2.1 he
    exact Prod.ext e f
  rw [sq, ← Finset.card_product]
  apply le_trans _ (Nat.mul_le_mul_left _ hb)
  apply Finset.card_le_mul_card_image
  intro u he
  obtain ⟨pu,qu,bu,cu,_⟩ := hu u he
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul (divisor_le_dmax bu) (divisor_le_dmax cu))
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z : ℚ × ℚ => (x z.1,y z.1))
  · intro z hz
    have eq := (Finset.mem_filter.mp hz).2
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x z.2,congrArg Prod.fst eq.symm⟩,pu.ne'⟩,
      Nat.mem_divisors.mpr ⟨⟨y z.2,congrArg Prod.snd eq.symm⟩,qu.ne'⟩⟩
  intro z hz w hw he'
  obtain ⟨hz',ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw',ew⟩ := Finset.mem_filter.mp hw
  obtain ⟨za,zb⟩ := Finset.mem_product.mp hz'
  obtain ⟨wa,wb⟩ := Finset.mem_product.mp hw'
  have ex : x z.1 = x w.1 := congrArg Prod.fst he'
  have ey : y z.1 = y w.1 := congrArg Prod.snd he'
  have e₁ : x z.1 * x z.2 = x w.1 * x w.2 := congrArg Prod.fst (ez.trans ew.symm)
  have e₂ : y z.1 * y z.2 = y w.1 * y w.2 := congrArg Prod.snd (ez.trans ew.symm)
  rw [← ex] at e₁
  rw [← ey] at e₂
  have fx := Nat.eq_of_mul_eq_mul_left (hs _ za).1 e₁
  have fy := Nat.eq_of_mul_eq_mul_left (hs _ za).2.1 e₂
  have recover := fun a h => (hs a h).2.2.2.2
  exact Prod.ext ((recover _ za).symm.trans (by rw [ex,ey,recover _ wa]))
    ((recover _ zb).symm.trans (by rw [fx,fy,recover _ wb]))

theorem rational_height_divisor (S : Finset ℚ) (x y : ℚ → ℕ) (H : ℕ)
    (hs : ∀ a ∈ S, 0 < x a ∧ 0 < y a ∧ x a ≤ H ∧ y a ≤ H ∧ (x a : ℚ) / y a = a)
    (hc : ∀ a ∈ S, Nat.Coprime (x a) (y a)) :
    S.card ^ 2 ≤ (dmax (H*H))^4 * (pairs S S (· * ·)).card := by
  let X := fun a => (x a).primeFactors
  let Y := fun a => (y a).primeFactors
  let P := S.biUnion fun a => X a ∪ Y a
  have h : ∀ a ∈ S, X a ∪ Y a ⊆ P ∧ Disjoint (X a) (Y a) ∧
      2^(X a ∪ Y a).card ≤ dmax (H*H) := by
    intro a ha
    obtain ⟨hp,hq,hb,hd,_⟩ := hs a ha
    refine ⟨fun _ h => Finset.mem_biUnion.mpr ⟨a,ha,h⟩,(hc a ha).disjoint_primeFactors,?_⟩
    unfold X Y
    rw [← Nat.primeFactors_mul hp.ne' hq.ne']
    exact support_cost _ _ (Nat.mul_pos hp hq) (Nat.mul_le_mul hb hd)
  obtain ⟨A,ha,hn,hd⟩ := select_orthant S P X Y _ h
  have cross : ∀ a ∈ A, ∀ b ∈ A, Nat.Coprime (x a) (y b) := by
    intro a h₁ b h₂
    apply Nat.coprime_of_dvd
    intro p hp hx hy
    exact Finset.disjoint_left.mp (hd a h₁ b h₂)
      (Nat.mem_primeFactors.mpr ⟨hp,hx,(hs a (ha h₁)).1.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨hp,hy,(hs b (ha h₂)).2.1.ne'⟩)
  have hsub : pairs A A (· * ·) ⊆ pairs S S (· * ·) :=
    Finset.image_mono (fun z : ℚ × ℚ => z.1 * z.2) (Finset.product_subset_product ha ha)
  have he := (orthant_products A x y H (fun a h' => hs a (ha h')) cross).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  apply le_trans (Nat.pow_le_pow_left hn 2)
  rw [mul_pow, show (4 : ℕ) = 2+2 from rfl, pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ he

end IntegerSumProductAdelicSystems
