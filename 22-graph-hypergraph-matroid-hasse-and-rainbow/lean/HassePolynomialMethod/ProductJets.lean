import HassePolynomialMethod.TensorExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {R I T : Type*} [CommRing R] [Fintype I] [Fintype T]

/-- Hasse coefficient of a sum of decomposable polynomials at a grid point. -/
def mixed (c : T → R) (P : I → T → R[X]) (a : I → R) (d : I → ℕ) : R :=
  ∑ t, c t * ∏ i, (hasseDeriv (d i) (P i t)).eval (a i)

/-- Coefficient array in the standard rectangular basis. -/
def normal (S : I → Finset R) (w : I → R → ℕ) (c : T → R) (P : I → T → R[X])
    (d : I → ℕ) : R :=
  tensor c (fun i t j => (P i t %ₘ divisor (S i) (w i)).coeff j) d

theorem rectangular (S : I → Finset R) (hs : ∀ i, Apart (S i))
    (w : I → R → ℕ) (c : T → R) (P : I → T → R[X]) :
    (∀ d, normal S w c P d = 0) ↔
      ∀ a, (∀ i, a i ∈ S i) → ∀ d, (∀ i, d i < w i (a i)) → mixed c P a d = 0 := by
  classical
  let L (i : I) (t : T) (x : R × ℕ) := (hasseDeriv x.2 (P i t)).eval x.1
  let ok (i : I) (x : R × ℕ) := x.1 ∈ S i ∧ x.2 < w i x.1
  let U (i : I) (t : T) (x : R × ℕ) := if ok i x then L i t x else 0
  have line (i : I) (u : T → R) :
      (∀ j, ∑ t, u t * (P i t %ₘ divisor (S i) (w i)).coeff j = 0) ↔
        ∀ x, ∑ t, u t * U i t x = 0 := by
    rw [coeff_zero_iff u (fun t => P i t %ₘ divisor (S i) (w i))]
    have h := residue_test (hs i) (w i) (∑ t, u t • P i t)
    simp only [← modByMonicHom_apply,map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul] at h
    simp only [modByMonicHom_apply] at h
    rw [h]
    constructor
    · rintro f ⟨a,j⟩
      by_cases ok' : ok i (a,j)
      · simpa [U,ok',L] using f a ok'.1 j ok'.2
      · simp [U,ok']
    · intro f a ha j hj
      simpa [U,ok,ha,hj,L] using f (a,j)
  unfold normal
  rw [tensor_iff _ U line c,masked_iff L ok c]
  constructor
  · intro h a ha d hd
    exact h (fun i => (a i,d i)) fun i => ⟨ha i,hd i⟩
  · intro h x hx
    exact h (fun i => (x i).1) (fun i => (hx i).1) (fun i => (x i).2) fun i => (hx i).2

/-- Any downward closed shape can be decomposed into boxes. -/
theorem lower_jets (S : I → Finset R) (hs : ∀ i, Apart (S i))
    (D : (I → ℕ) → Prop) (lower : ∀ a b, (∀ i, a i ≤ b i) → D b → D a)
    (c : T → R) (P : I → T → R[X]) :
    (∀ b, D b → ∀ d, normal S (fun i _ => b i + 1) c P d = 0) ↔
      ∀ a, (∀ i, a i ∈ S i) → ∀ b, D b → mixed c P a b = 0 := by
  simp_rw [rectangular S hs]
  exact ⟨fun h a ha b hb => h b hb a ha b (fun _ => Nat.lt_succ_self _),
    fun h b hb a ha d hd => h a ha d (lower d b (fun i => Nat.le_of_lt_succ (hd i)) hb)⟩

theorem total_jets (S : I → Finset R) (hs : ∀ i, Apart (S i)) (M : ℕ)
    (c : T → R) (P : I → T → R[X]) :
    (∀ b : I → ℕ, (∑ i, b i) < M → ∀ d, normal S (fun i _ => b i + 1) c P d = 0) ↔
      ∀ a, (∀ i, a i ∈ S i) → ∀ b, (∑ i, b i) < M → mixed c P a b = 0 :=
  lower_jets S hs (fun b => (∑ i, b i) < M)
    (fun _ _ le h => lt_of_le_of_lt (sum_le_sum fun i _ => le i) h) c P

variable {H : Type*}

open scoped Classical in
def slit (S : I → Finset R) (z : H → I → R) (f : H → I) (i : I) : Finset R :=
  (S i).filter fun a => ∀ h, f h = i → a ≠ z h i

theorem punctures (S : I → Finset R) (hs : ∀ i, Apart (S i)) (z : H → I → R)
    (M : ℕ) (c : T → R) (P : I → T → R[X]) :
    (∀ f : H → I, ∀ b : I → ℕ, (∑ i, b i) < M →
        ∀ d, normal (slit S z f) (fun i _ => b i + 1) c P d = 0) ↔
      ∀ a, (∀ i, a i ∈ S i) → (∀ h, a ≠ z h) →
        ∀ b, (∑ i, b i) < M → mixed c P a b = 0 := by
  classical
  have ha (f : H → I) (i : I) : Apart (slit S z f i) :=
    fun x hx y hy => hs i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  constructor
  · intro h a hS hz
    have ht (u : H) : ∃ i, a i ≠ z u i := not_forall.mp fun e => hz u (funext e)
    choose f hf using ht
    apply (total_jets _ (ha f) M c P).mp (h f) a
    intro i
    exact mem_filter.mpr ⟨hS i,fun u hu => hu ▸ hf u⟩
  · intro h f
    apply (total_jets _ (ha f) M c P).mpr
    intro a hS
    apply h a (fun i => (mem_filter.mp (hS i)).1)
    exact fun u eq => (mem_filter.mp (hS (f u))).2 u rfl (congrFun eq _)
end HassePolynomialMethod
