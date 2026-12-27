import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProjectors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic

open TensorProduct MulOpposite
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {w a b : R} {I J : A}
def mon (I J : A) (k : Grid) := I^k.1.val*J^k.2.val

theorem commLeft (e : J*I=w • (I*J)) (n : ℕ) : J*I^n=w^n • (I^n*J) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,smul_mul_assoc,mul_assoc,e,
      mul_smul_comm,smul_smul,mul_assoc]

theorem commRight (e : J*I=w • (I*J)) (n : ℕ) : J^n*I=w^n • (I*J^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,ih,mul_smul_comm,← mul_assoc,e,
      smul_mul_assoc,smul_smul,mul_assoc,mul_comm (w^n)]

theorem degreeThree {X : A} (p : X^3=algebraMap R A a) (i : Fin 3) :
    ∃ (k : Fin 3) (s : R), X*X^i.val=s • X^k.val := by
  fin_cases i
  · exact ⟨1,1,by simp⟩
  · exact ⟨2,1,by simp [sq]⟩
  · exact ⟨0,a,by simpa [pow_succ',Algebra.smul_def] using p⟩

theorem generatorSpan (e : J*I=w • (I*J)) (p : I^3=algebraMap R A a)
    (q : J^3=algebraMap R A b) (gen : Algebra.adjoin R {I,J}=⊤) :
    ⊤ ≤ Submodule.span R (Set.range (mon I J)) := by
  let S := Submodule.span R (Set.range (mon I J))
  have base (i j : Fin 3) : I^i.val*J^j.val ∈ S := Submodule.subset_span ⟨(i,j),rfl⟩
  have aux (x : A) (hx : x ∈ ({I,J} : Set A)) (y : A) (hy : y ∈ S) : x*y ∈ S := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      change x*(I^i.val*J^j.val) ∈ S
      rcases hx with rfl|h
      · obtain ⟨k,s,r⟩ := degreeThree p i
        rw [← mul_assoc,r,smul_mul_assoc]
        exact S.smul_mem _ (base k j)
      · obtain rfl := Set.mem_singleton_iff.mp h
        obtain ⟨k,s,r⟩ := degreeThree q j
        rw [← mul_assoc,commLeft e,smul_mul_assoc,mul_assoc,r,mul_smul_comm]
        exact S.smul_mem _ (S.smul_mem _ (base i k))
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact S.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact S.smul_mem _ hu
  intro x hx
  clear hx
  have m : x ∈ Algebra.adjoin R {I,J} := gen.symm ▸ Algebra.mem_top
  have k : ∀ y ∈ S, x*y ∈ S := by
    induction m using Algebra.adjoin_induction with
    | mem u hu => exact aux u hu
    | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact S.smul_mem r hy
    | add u v _ _ hu hv => intro y hy; rw [add_mul]; exact S.add_mem (hu _ hy) (hv _ hy)
    | mul u v _ _ hu hv => intro y hy; rw [mul_assoc]; exact hu _ (hv _ hy)
  simpa using k 1 (by simpa using base 0 0)

theorem cyclicAzumaya [Nontrivial R] [FaithfulSMul R A]
    (h : w^2+w+1=0) (ht : IsUnit (3:R)) (ha : IsUnit a) (hb : IsUnit b)
    (e : J*I=w • (I*J)) (p : I^3=algebraMap R A a)
    (q : J^3=algebraMap R A b) (gen : Algebra.adjoin R {I,J}=⊤) :
    IsAzumaya R A ∧ Module.finrank R A=9 := by
  have ni : IsUnit I := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (p.symm ▸ ha.map _)
  have nj : IsUnit J := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (q.symm ▸ hb.map _)
  obtain ⟨u,hu⟩ := ni.exists_left_inv
  obtain ⟨v,hv⟩ := nj.exists_right_inv
  apply azumayaCriterion (mon I J) (fun i => (ni.pow _).mul (nj.pow _)) (generatorSpan e p q gen)
  apply projectors h ht _ (J ⊗ₜ[R] op v) (u ⊗ₜ[R] op I)
  · intro j
    simp only [act,mon,AlgHom.mulLeftRight_apply,unop_op,← mul_assoc,commLeft e,smul_mul_assoc]
    rw [mul_assoc _ (J^_),mul_assoc,← mul_assoc J,← pow_mul_comm',mul_assoc (J^_), hv,mul_one]
  · intro j
    simp only [act,mon,AlgHom.mulLeftRight_apply,unop_op,mul_assoc,commRight e,mul_smul_comm]
    rw [← mul_assoc (I^_),pow_mul_comm',mul_assoc I,← mul_assoc u,hu,one_mul]

end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
