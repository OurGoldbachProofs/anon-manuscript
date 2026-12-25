import AffineShiftedStrip.Totient
import AffineShiftedStrip.DisproofsAndBarriers

/-! Prime powers on a monic layer. The total mass follows from factoring
the separable Frobenius polynomial, without a limiting prime estimate. -/
namespace AffineShiftedStrip.PrimeLayers
open Finset Polynomial Places Singular
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] {h A : K[X]} {m : ℕ}

def mangoldt (A : K[X]) : ℝ :=
  if e : ∃ P : Place K, ∃ j : ℕ, 0 < j ∧ A = P.1^j then (deg e.choose:ℝ) else 0

theorem unique_base {P Q : Place K} {i j : ℕ} (hi : 0 < i) (he : P.1^i = Q.1^j) :
    P = Q := by
  have hd : P.1 ∣ Q.1^j := he ▸ dvd_pow_self P.1 hi.ne'
  exact Subtype.ext (eq_of_monic_of_associated P.2.1 Q.2.1
    (P.2.2.associated_of_dvd Q.2.2 (P.2.2.prime.dvd_of_dvd_pow hd)))

theorem prime_weight (P : Place K) {i : ℕ} (hi : 0 < i) :
    mangoldt (P.1^i) = deg P := by
  have ex : ∃ Q : Place K, ∃ j : ℕ, 0 < j ∧ P.val^i = Q.1^j := ⟨P,i,hi,rfl⟩
  rw [mangoldt,dite_eq_left ex]
  obtain ⟨j,_,he⟩ := ex.choose_spec
  exact congrArg (fun t => (deg t:ℝ)) (unique_base hi he).symm

theorem divisor_bound (S : Finset (Place K)) (hh : h ≠ 0)
    (hs : ∀ P ∈ S, divides h P) : ∑ P ∈ S, deg P ≤ h.natDegree := by
  have cp := coprime_family (s := S) (P := fun P : Place K => P.val)
    Subtype.val_injective.injOn (fun P _ => P.2.1) (fun P _ => P.2.2)
  have bound := natDegree_le_of_dvd (prod_dvd_of_coprime cp hs) hh
  rw [natDegree_prod_of_monic _ _ (fun P _ => P.2.1)] at bound
  exact bound

theorem split_support (f g : K[X]) (hs : Squarefree f)
    (all : ∀ p : K[X], Prime p → p ∣ f → p ∣ g) : f ∣ g := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hs.ne_zero rfl).elim
  | h₂ _ hu => exact hu.dvd
  | h₃ x p _ hp ih =>
    have hr : ¬p ∣ x := fun hd => hp.not_isUnit (hs p (mul_dvd_mul_left p hd))
    exact (hp.irreducible.coprime_iff_not_dvd.mpr hr).isRelPrime.mul_dvd
      (all p hp (dvd_mul_right p x))
      (ih hs.of_mul_right fun q hq hd => all q hq (dvd_mul_of_dvd_right hd p))

variable [Fintype K]

def bases (K : Type*) [Field K] [Fintype K] (m : ℕ) :=
  (table K m).filter (fun P => deg P ∣ m)

theorem mem_bases (hm : 0 < m) (P : Place K) : P ∈ bases K m ↔ deg P ∣ m := by
  rw [bases,mem_filter,mem_table,and_iff_right_of_imp (fun hd => Nat.le_of_dvd hm hd)]

theorem total_mass (K : Type*) [Field K] [Fintype K] (hm : 0 < m) :
    ∑ P ∈ bases K m, deg P = (Fintype.card K)^m := by
  let F : K[X] := X^((Fintype.card K)^m)-X
  have hq : 1 < (Fintype.card K)^m := one_lt_pow₀ Fintype.one_lt_card hm.ne'
  have he : F.natDegree = (Fintype.card K)^m := natDegree_X_pow_sub_X hq
  have hf : Squarefree F := by
    apply Separable.squarefree
    rw [separable_def,show F = X^((Fintype.card K)^m)-X by rfl,
      derivative_sub,derivative_X_pow,derivative_X,Nat.cast_pow,FiniteField.cast_card_eq_zero,
      zero_pow hm.ne',map_zero,zero_mul,zero_sub]
    exact isCoprime_one_right.neg_right
  have eq (P : Place K) : P ∈ bases K m ↔ P.1 ∣ F := by
    rw [mem_bases hm,deg,P.2.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,Nat.card_eq_fintype_card]
  refine le_antisymm ((divisor_bound _ hf.ne_zero (fun P hP => (eq P).mp hP)).trans_eq he) ?_
  have hd : F ∣ ∏ P ∈ bases K m, P.1 := by
    apply split_support F _ hf
    intro p hp hpf
    let P : Place K := ⟨normalize p,monic_normalize hp.ne_zero,
      (normalize_associated p).symm.irreducible hp.irreducible⟩
    have hi := (eq P).mpr ((normalize_associated p).dvd.trans hpf)
    exact (normalize_associated p).symm.dvd.trans (dvd_prod_of_mem (fun Q => Q.1) hi)
  have hl := natDegree_le_of_dvd hd
    (monic_prod_of_monic (bases K m) (fun Q => Q.1) (fun Q _ => Q.2.1)).ne_zero
  rw [he,natDegree_prod_of_monic _ _ (fun Q _ => Q.2.1)] at hl
  exact hl

def layer (h : K[X]) (m : ℕ) :=
  let : Fintype (Monics K m) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  (univ.image fun A : Monics K m => A.1).filter fun A => IsCoprime A h

theorem layer_mem : A ∈ layer h m ↔ (A.Monic ∧ A.natDegree = m) ∧ IsCoprime A h := by
  let : Fintype (Monics K m) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  unfold layer
  rw [mem_filter,mem_image]
  refine and_congr_left' ⟨?_,fun u => ⟨⟨A,u⟩,mem_univ _,rfl⟩⟩
  rintro ⟨x,_,rfl⟩
  exact x.2

def mass (h : K[X]) (m : ℕ) := ∑ A ∈ layer h m, mangoldt A

def removed (h : K[X]) (m : ℕ) := (bases K m).filter (divides h)

theorem mass_primes (h : K[X]) (hm : 0 < m) :
    mass h m = ∑ P ∈ bases K m with ¬ divides h P, (deg P:ℝ) := by
  let S := (bases K m).filter fun P => ¬ divides h P
  let f := fun P : Place K => P.1^(m/deg P)
  have pos (P : Place K) (hp : P ∈ S) : 0 < m/deg P :=
    Nat.div_pos (Nat.le_of_dvd hm ((mem_bases hm P).mp (mem_filter.mp hp).1)) (deg_pos P)
  have sub : S.image f ⊆ layer h m := by
    intro A ha
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
    rw [layer_mem]
    refine ⟨⟨P.2.1.pow _,?_⟩,(P.2.2.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).pow_left⟩
    rw [show f P = P.1^(m/deg P) by rfl,natDegree_pow]
    exact Nat.div_mul_cancel ((mem_bases hm P).mp (mem_filter.mp hp).1)
  have inj : Set.InjOn f S := fun P hp _ _ he => unique_base (pos P hp) he
  unfold mass
  rw [← sum_subset sub (f := mangoldt) ?_,sum_image inj]
  · exact sum_congr rfl fun P hP => prime_weight P (pos P hP)
  intro A ha out
  obtain ⟨⟨_,hd⟩,cp⟩ := layer_mem.mp ha
  unfold mangoldt
  split
  next ex =>
    obtain ⟨P,j,hj,rfl⟩ := ex
    rw [natDegree_pow] at hd
    have hv : deg P ∣ m := ⟨j,hd.symm.trans (Nat.mul_comm _ _)⟩
    have hq := P.2.2.coprime_iff_not_dvd.mp ((IsCoprime.pow_left_iff hj).mp cp)
    have eq : m/deg P = j := by
      rw [← hd]
      exact Nat.mul_div_cancel _ (deg_pos P)
    exact (out (mem_image.mpr ⟨P,mem_filter.mpr ⟨(mem_bases hm P).mpr hv,hq⟩,
      by simp only [f,eq]⟩)).elim
  rfl

theorem mass_exact (h : K[X]) (hm : 0 < m) :
    mass h m = (Fintype.card K:ℝ)^m - ∑ P ∈ removed h m, (deg P:ℝ) := by
  rw [mass_primes h hm,eq_sub_iff_add_eq,add_comm,removed,sum_filter_add_sum_filter_not]
  exact_mod_cast total_mass K hm

theorem mass_le (h : K[X]) (m : ℕ) : mass h m ≤ (Fintype.card K:ℝ)^m := by
  by_cases hm : 0 < m
  · rw [mass_exact h hm]
    exact sub_le_self _ (sum_nonneg fun i _ => by positivity)
  have hz (A : K[X]) (ha : A ∈ layer h m) : mangoldt A = 0 := by
    have hd := (layer_mem.mp ha).1.2
    unfold mangoldt
    split
    next ex =>
      obtain ⟨P,i,hi,rfl⟩ := ex
      rw [natDegree_pow] at hd
      exact (hm (hd ▸ Nat.mul_pos hi P.2.2.natDegree_pos)).elim
    rfl
  rw [mass,sum_eq_zero hz]
  positivity

theorem mass_lower (hh : h ≠ 0) (hm : 0 < m) :
    (Fintype.card K:ℝ)^m - h.natDegree ≤ mass h m := by
  rw [mass_exact _ hm]
  apply sub_le_sub_left
  exact_mod_cast divisor_bound (removed h m) hh (fun _ hi => (mem_filter.mp hi).2)

theorem gap_exists (hh : h ≠ 0) (hu : ¬ IsUnit h) :
    ∃ m : ℕ, 0 < m ∧ mass h m < (Fintype.card K:ℝ)^m := by
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hh
  let P : Place K := ⟨normalize p,monic_normalize hp.ne_zero,(normalize_associated p).symm.irreducible hp⟩
  have hm : 0 < deg P := deg_pos P
  have hi : P ∈ removed h (deg P) :=
    mem_filter.mpr ⟨(mem_bases hm P).mpr (dvd_refl _),(normalize_associated p).dvd.trans hd⟩
  refine ⟨_,hm,?_⟩
  rw [mass_exact h hm]
  exact sub_lt_self _ (sum_pos' (fun _ _ => by positivity) ⟨P,hi,by exact_mod_cast hm⟩)

end
end AffineShiftedStrip.PrimeLayers
