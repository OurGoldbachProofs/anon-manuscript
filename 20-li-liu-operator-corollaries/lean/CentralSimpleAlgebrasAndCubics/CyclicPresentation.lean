import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

/-- The three relations on the free associative algebra, with generators indexed by Bool. -/
def relations (a b ω : F) (u v : FreeAlgebra F Bool) : Prop :=
  (u = (FreeAlgebra.ι F false)^3 ∧ v = algebraMap F _ a) ∨
  (u = (FreeAlgebra.ι F true)^3 ∧ v = algebraMap F _ b) ∨
  (u = FreeAlgebra.ι F true * FreeAlgebra.ι F false ∧
    v = ω • (FreeAlgebra.ι F false * FreeAlgebra.ι F true))

abbrev Symbol (a b ω : F) := RingQuot (relations a b ω)

variable (a b ω : F)

def X : Symbol a b ω := RingQuot.mkAlgHom F (relations a b ω) (FreeAlgebra.ι F false)

def Y : Symbol a b ω := RingQuot.mkAlgHom F (relations a b ω) (FreeAlgebra.ι F true)

theorem cubeX : X a b ω ^ 3 = algebraMap F _ a := by
  have h := RingQuot.mkAlgHom_rel F (s := relations a b ω) (x := FreeAlgebra.ι F false ^ 3)
    (y := algebraMap F _ a) (Or.inl ⟨rfl, rfl⟩)
  rw [map_pow, AlgHom.commutes] at h
  exact h

theorem cubeY : Y a b ω ^ 3 = algebraMap F _ b := by
  have h := RingQuot.mkAlgHom_rel F (s := relations a b ω) (x := FreeAlgebra.ι F true ^ 3)
    (y := algebraMap F _ b) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [map_pow, AlgHom.commutes] at h
  exact h

theorem braid : Y a b ω * X a b ω = ω • (X a b ω * Y a b ω) := by
  have h := RingQuot.mkAlgHom_rel F (s := relations a b ω)
    (x := FreeAlgebra.ι F true * FreeAlgebra.ι F false)
    (y := ω • (FreeAlgebra.ι F false * FreeAlgebra.ι F true)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rw [map_mul, map_smul, map_mul] at h
  exact h

variable {a b ω}
variable {A : Type*} [Ring A] [Algebra F A] {u v : A}

def realize (hu : u^3 = algebraMap F _ a) (hv : v^3 = algebraMap F _ b)
    (huv : v * u = ω • (u * v)) : Symbol a b ω →ₐ[F] A :=
  RingQuot.liftAlgHom F (s := relations a b ω)
    ⟨FreeAlgebra.lift F (fun c => if c then v else u), by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [hu, hv, huv]⟩

theorem realize_X (hu : u^3 = algebraMap F _ a) (hv : v^3 = algebraMap F _ b)
    (huv : v * u = ω • (u * v)) : realize hu hv huv (X a b ω) = u := by
  simp [X, realize]

theorem realize_Y (hu : u^3 = algebraMap F _ a) (hv : v^3 = algebraMap F _ b)
    (huv : v * u = ω • (u * v)) : realize hu hv huv (Y a b ω) = v := by
  simp [Y, realize]

theorem hom_ext {f g : Symbol a b ω →ₐ[F] A} (hx : f (X a b ω) = g (X a b ω))
    (hy : f (Y a b ω) = g (Y a b ω)) : f = g := by
  apply RingQuot.ringQuot_ext' F
  apply FreeAlgebra.hom_ext
  funext c
  cases c
  · exact hx
  · exact hy

variable (a b ω)

theorem y_mul_xpow (n : ℕ) :
    Y a b ω * X a b ω ^ n = ω ^ n • (X a b ω ^ n * Y a b ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, braid,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

theorem ypow_mul_x (n : ℕ) :
    Y a b ω ^ n * X a b ω = ω ^ n • (X a b ω * Y a b ω ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, braid,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', ← pow_succ]

def word (ij : Fin 3 × Fin 3) : Symbol a b ω := X a b ω ^ ij.1.val * Y a b ω ^ ij.2.val

def words := Submodule.span F (Set.range (word a b ω))

theorem word_mem (i j : Fin 3) : X a b ω ^ i.val * Y a b ω ^ j.val ∈ words a b ω :=
  Submodule.subset_span ⟨(i,j), rfl⟩

theorem left_X (i j : Fin 3) : X a b ω * word a b ω (i,j) ∈ words a b ω := by
  unfold word
  dsimp only
  rw [← mul_assoc, ← pow_succ']
  fin_cases i
  · exact word_mem a b ω 1 j
  · exact word_mem a b ω 2 j
  · change X a b ω ^ 3 * Y a b ω ^ j.val ∈ _
    rw [cubeX, ← Algebra.smul_def]
    exact (words a b ω).smul_mem a (by simpa using word_mem a b ω 0 j)

theorem left_Y (i j : Fin 3) : Y a b ω * word a b ω (i,j) ∈ words a b ω := by
  unfold word
  dsimp only
  rw [← mul_assoc, y_mul_xpow, smul_mul_assoc, mul_assoc, ← pow_succ']
  apply Submodule.smul_mem
  fin_cases j
  · exact word_mem a b ω i 1
  · exact word_mem a b ω i 2
  · change X a b ω ^ i.val * Y a b ω ^ 3 ∈ _
    rw [cubeY, ← Algebra.commutes, ← Algebra.smul_def]
    exact (words a b ω).smul_mem b (by simpa using word_mem a b ω i 0)

theorem left_mem (z : Symbol a b ω)
    (hz : ∀ i j, z * word a b ω (i,j) ∈ words a b ω) :
    ∀ q ∈ words a b ω, z * q ∈ words a b ω := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q h => obtain ⟨⟨i,j⟩,rfl⟩ := h; exact hz i j
  | zero => rw [mul_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hp

theorem span_top : words a b ω = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨q, rfl⟩ := RingQuot.mkAlgHom_surjective F (relations a b ω) z
  suffices ∀ t ∈ words a b ω, RingQuot.mkAlgHom F (relations a b ω) q * t ∈ words a b ω by
    simpa using this 1 (by simpa using word_mem a b ω 0 0)
  induction q using FreeAlgebra.induction with
  | grade0 r =>
    intro t ht
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r ht
  | grade1 c =>
    cases c
    · exact left_mem a b ω _ (left_X a b ω)
    · exact left_mem a b ω _ (left_Y a b ω)
  | mul q r hq hr =>
    intro t ht
    rw [map_mul, mul_assoc]
    exact hq _ (hr t ht)
  | add q r hq hr =>
    intro t ht
    rw [map_add, add_mul]
    exact add_mem (hq t ht) (hr t ht)

theorem coordinates (z : Symbol a b ω) :
    ∃ c : Fin 3 × Fin 3 → F, ∑ ij, c ij • word a b ω ij = z :=
  (Submodule.mem_span_range_iff_exists_fun F).mp
    (show z ∈ words a b ω by rw [span_top]; exact Submodule.mem_top)

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
