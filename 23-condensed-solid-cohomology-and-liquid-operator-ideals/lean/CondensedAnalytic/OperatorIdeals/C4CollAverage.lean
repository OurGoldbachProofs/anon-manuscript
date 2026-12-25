import CondensedAnalytic.OperatorIdeals.C4CollSkew

/-! An elementary average of a nonnegative weight over all linear maps.
The same map controls every exceptional stratum. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Finset Module CondensedAnalytic.OperatorIdeals.Geometry
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
abbrev Parameter (p : ℕ) := Fin 18 → ZMod p

section Selection
variable {S : Type} [AddCommGroup S] [Module (ZMod p) S]
abbrev Maps (p : ℕ) [Fact p.Prime] (S : Type) [AddCommGroup S] [Module (ZMod p) S] :=
  Parameter p →ₗ[ZMod p] S

lemma eval_on (g : Parameter p) (hg : g ≠ 0) (x : S) :
    ∃ A : Maps p S, A g = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  change g i ≠ 0 at hi
  let f : Parameter p →ₗ[ZMod p] ZMod p := LinearMap.proj i
  exact ⟨f.smulRight ((g i)⁻¹ • x),smul_inv_smul₀ hi _⟩

variable [Fintype S]
lemma avg_eval [Fintype (Maps p S)] (g : Parameter p) (hg : g ≠ 0) (f : S → ℕ) :
    Fintype.card S * (∑ A : Maps p S, f (A g)) = Fintype.card (Maps p S) * ∑ x, f x := by
  have hs (x : S) : ∑ A : Maps p S, f (A g + x) = ∑ A : Maps p S, f (A g) := by
    obtain ⟨M,rfl⟩ := eval_on g hg x
    exact Equiv.sum_comp (Equiv.addRight M) (fun A : Maps p S => f (A g))
  have ht (A : Maps p S) : ∑ x, f (A g + x) = ∑ x, f x := Equiv.sum_comp (Equiv.addLeft (A g)) f
  calc
    _ = ∑ x : S, ∑ A : Maps p S, f (A g + x) := by simp only [hs,sum_const,card_univ,smul_eq_mul]
    _ = _ := by rw [sum_comm]; simp only [ht,sum_const,card_univ,smul_eq_mul]

theorem select_linear (f : S → ℕ) (c : ℕ) (hf : ∑ x, f x ≤ Fintype.card S*c) :
    ∃ A : Maps p S, ∑ g ∈ univ.erase (0 : Parameter p), f (A g) ≤ p^18*c := by
  have : Finite (Maps p S) :=
    Finite.of_injective (fun A : Maps p S => (A : Parameter p → S)) (fun _ _ he => LinearMap.ext (congrFun he))
  let _ := Fintype.ofFinite (Maps p S)
  let I := univ.erase (0 : Parameter p)
  let cost (A : Maps p S) := ∑ g ∈ I, f (A g)
  obtain ⟨A,_,ha⟩ := exists_min_image (univ : Finset (Maps p S)) cost univ_nonempty
  refine ⟨A,?_⟩
  have hi : I.card ≤ p^18 := (card_le_univ I).trans_eq (by simp [Parameter,ZMod.card])
  have hb (g) (hg : g ∈ I) : ∑ M : Maps p S, f (M g) ≤ Fintype.card (Maps p S)*c := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := S))
    rw [avg_eval _ (mem_erase.mp hg).1,mul_left_comm (Fintype.card S)]
    exact Nat.mul_le_mul_left _ hf
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Maps p S))
  calc
    _ = ∑ _M : Maps p S, cost A := by simp [cost,I]
    _ ≤ ∑ M : Maps p S, cost M := sum_le_sum ha
    _ = ∑ g ∈ I, ∑ M : Maps p S, f (M g) := sum_comm
    _ ≤ ∑ _g ∈ I, Fintype.card (Maps p S)*c := sum_le_sum hb
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_left_comm (Fintype.card _)]
                exact Nat.mul_le_mul_right _ hi

end Selection

variable {E : Type} [AddCommGroup E] [Module (ZMod p) E] [Fintype E]
  {B : LinearMap.BilinForm (ZMod p) E}

def toll (j : ℕ) (a : family B) := if Bad B j a.val then p^(36-degree j) else 0
def tollSum (a : family B) := ∑ j ∈ range 5, toll j a

lemma toll_budget [Fintype (family B)] (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (hh : ∀ j ≤ 4, Nat.card {A : family B // Bad B j A.val} ≤ 10*p^degree j) :
    ∑ a : family B, tollSum a ≤ Fintype.card (family B) * 50 := by
  have aux (j : ℕ) (hj : j ∈ range 5) :
      (∑ a : family B, toll j a) ≤ Fintype.card (family B) * 10 := by
    have hj' : j ≤ 4 := by simpa [Nat.lt_succ_iff] using hj
    have h₁ := hh j hj'
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h₁
    have h₂ := family_card hb hd
    rw [Nat.card_eq_fintype_card] at h₂
    simp only [toll,← sum_filter,sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ h₁).trans ?_
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (show degree j ≤ 36 by unfold degree; split <;> omega),
      mul_comm 10]
    exact Nat.mul_le_mul_right _ h₂
  unfold tollSum
  rw [sum_comm]
  exact (sum_le_sum aux).trans_eq (by rw [sum_const,card_range,smul_eq_mul]; ring)

def exc (A : Maps p (family B)) (j : ℕ) :=
  (univ.erase 0).filter (fun g => Bad B j (A g).val)

lemma exc_bound (A : Maps p (family B)) (ha : ∑ g ∈ univ.erase 0, tollSum (A g) ≤ p^18*50)
    (j : ℕ) (hj : j ≤ 4) : (exc A j).card * p^(36-degree j) ≤ p^18*50 := by
  have hh (g : Parameter p) : toll j (A g) ≤ tollSum (A g) :=
    single_le_sum (f := fun i => toll i (A g)) (by intros; omega) (mem_range.mpr (by omega))
  refine le_trans ?_ ((sum_le_sum fun g _ => hh g).trans ha)
  simp only [toll,← sum_filter,sum_const,smul_eq_mul,exc]
  apply le_of_eq; congr 2

theorem regular (hp : 11 ≤ p) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (hh : ∀ j ≤ 4, Nat.card {A : family B // Bad B j A.val} ≤ 10*p^degree j) :
    ∃ A : Maps p (family B), (∀ j ≤ 3, (exc A j).card ≤ 64*p^(18-3*(j+1))) ∧
      ∀ g : Parameter p, g ≠ 0 → ¬Bad B 4 (A g).val := by
  let _ := Fintype.ofFinite (family B)
  obtain ⟨A,ha⟩ := select_linear (p := p) _ _ (toll_budget hb hd hh)
  have hp' : 0 < p := by omega
  refine ⟨A,fun j hj => ?_,fun g hg he => ?_⟩
  · have ht := exc_bound A ha j (by omega)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp' (36-degree j))
    refine ht.trans ?_
    rw [mul_assoc,← pow_add,show 18-3*(j+1)+(36-degree j)=18 by unfold degree; split <;> omega,
      mul_comm (p^18)]
    exact Nat.mul_le_mul_right _ (by decide)
  have hg' : g ∈ exc A 4 := mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_univ _⟩,he⟩
  have ht := (Nat.mul_le_mul_right _ (show 1 ≤ (exc A 4).card from card_pos.mpr ⟨_,hg'⟩)).trans
    (exc_bound A ha 4 le_rfl)
  change 1 * p^21 ≤ _ at ht
  rw [one_mul,show 21 = 18 + 3 by decide,pow_add] at ht
  have hh' := Nat.le_of_mul_le_mul_left ht (pow_pos hp' 18)
  have hk := Nat.pow_le_pow_left hp 3
  exact (by norm_num : ¬ ((11:ℕ)^3 ≤ 50)) (hk.trans hh')

end CondensedAnalytic.OperatorIdeals.Further
