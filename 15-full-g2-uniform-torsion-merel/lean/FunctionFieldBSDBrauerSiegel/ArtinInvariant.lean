module

public import FunctionFieldBSDBrauerSiegel.ArithmeticTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

variable {d p f s : ℕ}

def splitSpectrum (d : ℕ) : Spectrum d := ⟨fun _ => 1, by simp⟩

theorem splitInvariants (d : ℕ) :
    central (splitSpectrum d) = d ∧ special (splitSpectrum d) = 1 ∧
    ∀ k : ℕ, moment (splitSpectrum d) k = d := by
  simp [central, special, regularFactor, splitSpectrum, moment]

theorem splitPicard (Y : SurfaceData (splitSpectrum d)) : Y.rho = d :=
  Y.order.trans (splitInvariants d).1

theorem splitBrauer (Y : SurfaceData (splitSpectrum d)) (ht : Y.tors = 1) :
    (Y.brauer : ℝ) * Y.disc = Y.A := by
  rw [Y.leading, (splitInvariants d).2.1, ht]
  simp

theorem splitDegreeObstruction (hp : 1 < p) {B e : ℕ} (hb : 0 < B)
    (h : B*p^(2*s) = p^e) : 2*s ≤ e := by
  apply (pow_le_pow_iff_right₀ hp).mp
  rw [← h]
  exact Nat.le_mul_of_pos_left _ hb

theorem k3Order (hp : 1 < p) (Y : SurfaceData (splitSpectrum 22))
    (ha : Y.A = (p : ℝ)^(2*f)) (ht : Y.tors = 1) (hd : Y.disc = p^(2*s)) :
    s ≤ f ∧ Y.brauer = p^(2*f-2*s) := by
  have h := splitBrauer Y ht
  rw [ha, hd] at h
  have he : Y.brauer*p^(2*s) = p^(2*f) := by exact_mod_cast h
  have hs := splitDegreeObstruction hp Y.hbrauer he
  refine ⟨by omega, Nat.eq_of_mul_eq_mul_right (show 0 < p^(2*s) by positivity) ?_⟩
  rw [he, ← pow_add, Nat.sub_add_cancel hs]

theorem k3Minimal (hp : 1 < p) (hs : 0 < s) :
    1*p^(2*s) = p^(2*s) ∧ 1 < p^(2*s) ∧
    ¬ ∃ B : ℕ, 0 < B ∧ B*p^(2*s) = p^1 := by
  refine ⟨one_mul _, one_lt_pow₀ hp (by positivity), ?_⟩
  rintro ⟨B, hb, h⟩
  have := splitDegreeObstruction hp hb h
  omega

theorem k3AdmissibleTable (hp : 1 < p) (hf : s ≤ f) :
    p^(2*f-2*s) * p^(2*s) = p^(2*f) ∧ (p^(2*f-2*s) = 1 ↔ f = s) := by
  constructor
  · rw [← pow_add, Nat.sub_add_cancel (by omega : 2*s ≤ 2*f)]
  · constructor
    · intro h
      by_contra hn
      have := one_lt_pow₀ hp (by omega : 2*f-2*s ≠ 0)
      omega
    · rintro rfl
      simp

theorem k3AllTen :
    ∀ s : Fin 10, (3 : ℕ)^(20-2*(s.val+1))*3^(2*(s.val+1)) = 3^20 := by
  intro j
  exact (k3AdmissibleTable (p := 3) (f := 10) (s := j.val+1)
    (by decide) (by omega)).1

/-- One rational exceptional class and one invariant sum per orbit of length two. -/
def exceptionalSpectrum (n : ℕ) : Spectrum ((n+1)+n) :=
  ⟨Fin.addCases (fun _ : Fin (n+1) => (1 : ℂ)) (fun _ : Fin n => -1),
    fun i => by refine Fin.addCases ?_ ?_ i <;> simp⟩

theorem exceptionalProduct (n : ℕ) :
    special (exceptionalSpectrum n) = 2^n ∧ central (exceptionalSpectrum n) = n+1 := by
  constructor
  · unfold special
    rw [Fin.prod_univ_add]
    simp [regularFactor, exceptionalSpectrum]
    norm_num
  · have h := centralSum (exceptionalSpectrum n)
    rw [Fin.sum_univ_add] at h
    generalize central (exceptionalSpectrum n) = r at h ⊢
    norm_num [exceptionalSpectrum] at h
    exact_mod_cast h.symm

theorem primeSquareExample : (3 : ℕ)^(2*2-2*1) = 9 ∧ (3 : ℕ)^(2*1-2*1) = 1 := by
  decide

#print axioms splitInvariants
#print axioms splitPicard
#print axioms splitBrauer
#print axioms splitDegreeObstruction
#print axioms k3Order
#print axioms k3Minimal
#print axioms k3AdmissibleTable
#print axioms k3AllTen
#print axioms exceptionalProduct
#print axioms primeSquareExample

end FunctionFieldBSDBrauerSiegel
