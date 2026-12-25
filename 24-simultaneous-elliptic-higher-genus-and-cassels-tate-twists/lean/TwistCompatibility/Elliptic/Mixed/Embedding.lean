import TwistCompatibility.Elliptic.Mixed.Obstruction

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Obstruction

open QuadraticAlgebra Submodule

theorem D_nonsquare : ¬ IsSquare (D : ℚ) := by
  rw [isSquare_iff_exists_sq]
  rintro ⟨q,hq⟩
  apply nonsquare_five factors.2.2.1 (q : ℚ_[2])
  exact_mod_cast hq.symm

abbrev K := QuadraticAlgebra ℚ (D : ℚ) 0

theorem split_square (a : ℚ) :
    IsSquare (QuadraticAlgebra.C a : K) ↔ (∃ z : ℚ, a = z^2) ∨ (∃ z : ℚ, a = D*z^2) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨⟨r,s⟩,h⟩
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [sq,re_C,im_C,re_mul,im_mul] at hr hi
    have he : r*s = 0 := by linear_combination -hi/2
    rcases mul_eq_zero.mp he with he|he
    · right; exact ⟨s,by rw [hr,he]; ring⟩
    · left; exact ⟨r,by rw [hr,he]; ring⟩
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨⟨z,0⟩,by ext <;> simp [sq]⟩
    · exact ⟨⟨0,z⟩,by ext <;> simp [sq]; ring⟩

theorem rational_eq (x y : V) (z : ℚ) (h : (N x : ℚ)*N y = z^2) : x = y := by
  funext i
  let : Fact (primes i).Prime := ⟨(prime_list i).1⟩
  have hn (v : V) : (N v : ℚ) ≠ 0 := by exact_mod_cast (N_pos v).ne'
  have a := congrArg (padicValRat (primes i)) h
  rw [padicValRat.mul (hn _) (hn _),padicValRat.pow,padicValRat.of_nat,padicValRat.of_nat,
    ← Nat.factorization_def _ (prime_list i).1,← Nat.factorization_def _ (prime_list i).1,
    exponent,exponent] at a
  have hx : (x i).val < 2 := ZMod.val_lt _
  have hy : (y i).val < 2 := ZMod.val_lt _
  exact ZMod.val_injective 2 (by omega)

theorem kernel_relation (x y : V) :
    IsSquare (QuadraticAlgebra.C ((N x : ℚ)*N y) : K) ↔ x = y ∨ x = 1+y := by
  rw [split_square]
  constructor
  · rintro (⟨z,h⟩|⟨z,h⟩)
    · exact Or.inl (rational_eq x y z h)
    have hp : (N y : ℚ) * N (1+y) = D := by exact_mod_cast complementary y
    right
    apply rational_eq x (1+y) (z*(N (1+y) : ℚ))
    apply mul_left_cancel₀ (show (N y : ℚ) ≠ 0 by exact_mod_cast (N_pos y).ne')
    rw [← hp] at h
    linear_combination (N (1+y) : ℚ) * h
  · rintro (rfl|rfl)
    · exact Or.inl ⟨_,(sq _).symm⟩
    exact Or.inr ⟨1,by rw [one_pow,mul_one,mul_comm]; exact_mod_cast complementary y⟩

def line : Submodule F V := F ∙ (1 : V)
abbrev Classes := V ⧸ line

/-- The vector quotient realizes exactly the rational square classes in
the quadratic algebra coming from products of the eleven primes. -/
theorem quotient_model (x y : V) :
    line.mkQ x = line.mkQ y ↔ IsSquare (QuadraticAlgebra.C ((N x : ℚ)*N y) : K) := by
  rw [kernel_relation]
  change Submodule.Quotient.mk x = (Submodule.Quotient.mk y : Classes) ↔ _
  rw [Submodule.Quotient.eq,line,mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    rcases (by decide +kernel : ∀ z : F, z = 0 ∨ z = 1) a with rfl|rfl
    · rw [zero_smul] at ha
      exact Or.inl (sub_eq_zero.mp ha.symm)
    rw [one_smul] at ha
    exact Or.inr (sub_eq_iff_eq_add.mp ha.symm)
  · rintro (rfl|rfl)
    · exact ⟨0,by simp⟩
    exact ⟨1,by simp⟩

def embedding : W →ₗ[F] Classes := line.mkQ.comp W.subtype

theorem complement_excluded (x : W) : 1+x.val ∉ W := by
  intro h
  have h1 := (square_criterion _).mp x.property
  have h2 := (square_criterion _).mp h
  have he := congrArg (fun n : ℕ => n % 8) (complementary x.val)
  change N x.val * N (1+x.val) % 8 = D % 8 at he
  rw [Nat.mul_mod,h1,h2,factors.2.2.1] at he
  contradiction

theorem embedding_injective : Function.Injective embedding := by
  intro x y he
  rcases (kernel_relation _ _).mp ((quotient_model x.val y.val).mp he) with h|h
  · exact Subtype.ext h
  exact (complement_excluded y (h ▸ x.property)).elim

theorem distinct_classes (x y : W) :
    IsSquare (QuadraticAlgebra.C ((N x : ℚ)*N y) : K) ↔ x = y := by
  rw [← quotient_model]
  exact embedding_injective.eq_iff

end TwistCompatibility.Elliptic.Mixed.Obstruction
