import AlonTarsiAndRotaBasisSystems.AtrDriskoShear

/-!
# Bases with one marked vector in each row

Let `d j` represent the marked direction in row `j`, and let `f i`
annihilate the unmarked vectors of row `i`. Suppose these representatives
and functionals can be scaled so that `f i (d j) = 1` for all pairs.
Projection along `d j` identifies the quotient for output `j` with
the fixed space `ker (f 0)`. On input `i`, changing the projection
amounts to a shear with image in the common kernel of every `f i`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m : ℕ} {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

def project (φ : V →ₗ[K] K) (d : V) (h : φ d = 1) : V →ₗ[K] ↥(LinearMap.ker φ) :=
  LinearMap.codRestrict _ (LinearMap.id - φ.smulRight d) (fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self])

theorem project_apply (φ : V →ₗ[K] K) (d : V) (h : φ d = 1) (x : V) :
    (project φ d h x : V) = x - φ x • d := rfl

theorem project_self (φ : V →ₗ[K] K) (d : V) (h : φ d = 1) : project φ d h d = 0 := by
  apply Subtype.ext
  rw [project_apply, h, one_smul, sub_self, Submodule.coe_zero]

theorem projected_input (φ ψ : V →ₗ[K] K) (d : V) (h : φ d = 1) (hd : ψ d = 1)
    (x : Fin m → V) (hx : LinearIndependent K x) (hz : ∀ k, ψ (x k) = 0) :
    LinearIndependent K (fun k => project φ d h (x k)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let v := ∑ k, a k • x k
  have he : project φ d h v = 0 := by
    simp only [v, map_sum, map_smul]
    exact ha
  have hv : v = φ v • d := by
    have ht := congrArg Subtype.val he
    rw [project_apply, Submodule.coe_zero, sub_eq_zero] at ht
    exact ht
  have hp : ψ v = 0 := by simp [v, map_sum, map_smul, hz]
  have hu := congrArg ψ hv
  rw [hp, map_smul, hd, smul_eq_mul, mul_one] at hu
  rw [← hu, zero_smul] at hv
  exact Fintype.linearIndependent_iff.mp hx a hv

theorem lift_output {Y : Type*} [AddCommGroup Y] [Module K Y] (Q : V →ₗ[K] Y) (v : Fin (m+1) → V)
    (h0 : Q (v 0) = 0) (hv : v 0 ≠ 0)
    (h : LinearIndependent K (fun k : Fin m => Q (v k.succ))) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  have hp := congrArg Q ha
  simp only [map_add, map_sum, map_smul, h0, smul_zero, zero_add, map_zero] at hp
  have hs := Fintype.linearIndependent_iff.mp h (fun k => a k.succ) hp
  simp only [hs, zero_smul, Finset.sum_const_zero, add_zero] at ha
  exact Fin.cases ((smul_eq_zero.mp ha).resolve_right hv) hs

/-- All off-diagonal pairs, in cyclic order. -/
def offDiagonal (m : ℕ) : Ports (m + 1) m where
  toFun x := (x.1 + x.2.succ, x.2)
  invFun x := (x.1 - x.2.succ, x.2)
  left_inv := by rintro ⟨j,k⟩; exact Prod.ext (add_sub_cancel_right j k.succ) rfl
  right_inv := by rintro ⟨i,k⟩; exact Prod.ext (sub_add_cancel i k.succ) rfl

theorem off_simple (m : ℕ) : Simple (offDiagonal m) := by
  intro j k l h
  exact Fin.succ_injective m (add_left_cancel (show j + k.succ = j + l.succ from h))

/-- Reserve the diagonal and place the remaining vectors by the chosen permutations. -/
def schedule (σ : Palette (m + 1) m) (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  (Equiv.subLeft i).trans (Equiv.Perm.decomposeFin.symm (0, σ i))

theorem schedule_diag (σ : Palette (m + 1) m) (j : Fin (m + 1)) : schedule σ j j = 0 := by
  change Equiv.Perm.decomposeFin.symm (0, σ j) (j - j) = _
  rw [sub_self, Equiv.Perm.decomposeFin_symm_apply_zero]

theorem schedule_off (σ : Palette (m + 1) m) (j : Fin (m + 1)) (l : Fin m) :
    schedule σ (j + l.succ) j = (σ (j + l.succ) l).succ := by
  change Equiv.Perm.decomposeFin.symm (0, σ (j + l.succ)) (j + l.succ - j) = _
  rw [add_sub_cancel_left, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
  rfl

theorem kernel_dim [FiniteDimensional K V] (hV : Module.finrank K V = m + 1)
    (φ : V →ₗ[K] K) (d : V) (h : φ d = 1) :
    Module.finrank K ↥(LinearMap.ker φ) = m := by
  have hs : Function.Surjective φ := fun t => ⟨t • d, by rw [map_smul, h, smul_eq_mul, mul_one]⟩
  have hr := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, hV] at hr
  lia

/-- Use a different projection for each output, while placing every unmarked vector once. -/
theorem project_assignments [FiniteDimensional K V] (hV : Module.finrank K V = m + 1)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V) (hd : ∀ i j, f i (d j) = 1)
    (x : Fin (m + 1) → Fin m → V) (hx : ∀ i, LinearIndependent K (x i))
    (hz : ∀ i k, f i (x i k) = 0) :
    ∃ σ : Palette (m + 1) m, ∀ j : Fin (m + 1), LinearIndependent K
      (fun l : Fin m => project (f 0) (d j) (hd 0 j) (x (j + l.succ) (σ (j + l.succ) l))) := by
  let Y := LinearMap.ker (f 0)
  let Q := project (f 0) (d 0) (hd 0 0)
  let D (i : Fin (m + 1)) : Y →ₗ[K] K := (f i).comp Y.subtype
  let U : Submodule K Y := ⨅ i, LinearMap.ker (D i)
  have hu (j : Fin (m + 1)) : Q (d j) ∈ U := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    change f i (Q (d j)) = 0
    rw [project_apply, hd, one_smul, map_sub, hd, hd, sub_self]
  let L (e : Fin (m + 1) × Fin m) : Y →ₗ[K] Y :=
    LinearMap.id + (D (e.1 + e.2.succ)).smulRight (Q (d e.1))
  have hr (e : Fin (m + 1) × Fin m) (y : Y) : L e y - y ∈ U := by
    change y + D _ y • Q (d e.1) - y ∈ U
    rw [add_sub_cancel_left]
    exact U.smul_mem _ (hu e.1)
  have hk (e : Fin (m + 1) × Fin m) (y : Y) (hy : y ∈ U) : L e y = y := by
    have h : D (e.1 + e.2.succ) y = 0 := (Submodule.mem_iInf _).mp hy _
    change y + D _ y • Q (d e.1) = y
    rw [h, zero_smul, add_zero]
  have hb (i : Fin (m + 1)) : LinearIndependent K (fun l => Q (x i l)) :=
    projected_input (f 0) (f i) (d 0) (hd 0 0) (hd i 0) (x i) (hx i) (hz i)
  have he (j : Fin (m + 1)) (l k : Fin m) :
      L (j,l) (Q (x (j + l.succ) k)) =
        project (f 0) (d j) (hd 0 j) (x (j + l.succ) k) := by
    let i := j + l.succ
    have hdq : D i (Q (x i k)) = -(f 0 (x i k)) := by
      change f i (Q (x i k)) = _
      rw [project_apply, map_sub, hz, map_smul, hd, smul_eq_mul, mul_one, zero_sub]
    change Q (x i k) + D i (Q (x i k)) • Q (d j) = _
    rw [hdq]
    apply Subtype.ext
    change x i k - f 0 (x i k) • d 0 +
      (-(f 0 (x i k))) • (d j - f 0 (d j) • d 0) = x i k - f 0 (x i k) • d j
    rw [hd, one_smul, neg_smul, smul_sub]
    abel
  obtain ⟨σ, hσ⟩ := subspace_assignments (kernel_dim hV (f 0) (d 0) (hd 0 0))
    (off_simple m) ht U L hr hk (fun i l => Q (x i l)) hb
  refine ⟨σ, fun j => ?_⟩
  have h := hσ j
  change LinearIndependent K (fun l : Fin m =>
    L (j,l) (Q (x (j + l.succ) (σ (j + l.succ) l)))) at h
  simp_rw [he] at h
  exact h

/-- Every marked vector stays in its prescribed column. -/
def Marked (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) : Prop :=
  ∃ σ : Palette (m + 1) (m + 1), (∀ i, σ i i = 0) ∧
    ∀ j, ∃ C : Module.Basis (Fin (m + 1)) K V, ∀ i, C i = B i (σ i j)

theorem Marked.rota {B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V} (h : Marked B) :
    Atr.Rota B := by
  obtain ⟨σ, _, hb⟩ := h
  exact ⟨σ, hb⟩

theorem marked_of_normalized (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V) (hd : ∀ i j, f i (d j) = 1)
    (hq : ∀ i, ∃ a : K, B i 0 = a • d i) (hz : ∀ i (k : Fin m), f i (B i k.succ) = 0) :
    Marked B := by
  let : Module.Finite K V := Module.Finite.of_basis (B 0)
  have hV : Module.finrank K V = m + 1 := (Module.finrank_eq_card_basis (B 0)).trans
    (Fintype.card_fin _)
  obtain ⟨σ, hσ⟩ := project_assignments hV ht f d hd (fun i k => B i k.succ)
    (fun i => (B i).linearIndependent.comp _ (Fin.succ_injective m)) hz
  refine ⟨schedule σ, schedule_diag σ, fun j => ?_⟩
  let v (i : Fin (m + 1)) := B i (schedule σ i j)
  let Q := project (f 0) (d j) (hd 0 j)
  have hu : (v ∘ Equiv.addLeft j) 0 = B j 0 := by
    change B (j + 0) (schedule σ (j + 0) j) = _
    rw [add_zero, schedule_diag]
  have hn : Q ((v ∘ Equiv.addLeft j) 0) = 0 := by
    obtain ⟨a, ha⟩ := hq j
    rw [hu, ha, map_smul, project_self, smul_zero]
  have hl : LinearIndependent K v := by
    apply (linearIndependent_equiv (Equiv.addLeft j)).mp
    refine lift_output Q _ hn (by rw [hu]; exact (B j).ne_zero 0) ?_
    change LinearIndependent K (fun l : Fin m =>
      Q (B (j + l.succ) (schedule σ (j + l.succ) j)))
    simp_rw [schedule_off]
    exact hσ j
  have htop := hl.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hV])
  exact ⟨Module.Basis.mk hl htop.ge, fun i => Module.Basis.mk_apply _ _ _⟩

/-- Evaluation of the marked column of row `j` by the marked dual vector of row `i`. -/
def cross (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (i j : Fin (m + 1)) : K := (B i).coord 0 (B j 0)

/-- Vanishing of all minors through the top-left entry, which is one. -/
def RankOne (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) : Prop :=
  ∀ i j, cross B i j = cross B i 0 * cross B 0 j

theorem cross_self (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) (i : Fin (m + 1)) :
    cross B i i = 1 := by
  rw [cross, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_left rfl]

/-- A rank-one matrix of cross-evaluations suffices for the marked problem. -/
theorem rank_one_marked (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (hr : RankOne B) : Marked B := by
  have he (i : Fin (m + 1)) : cross B i 0 * cross B 0 i = 1 :=
    (hr i i).symm.trans (cross_self B i)
  let f (i : Fin (m + 1)) := cross B 0 i • (B i).coord 0
  let d (j : Fin (m + 1)) := cross B j 0 • B j 0
  refine marked_of_normalized B ht f d ?_ ?_ ?_
  · intro i j
    change cross B 0 i • ((B i).coord 0 (cross B j 0 • B j 0)) = 1
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    change cross B 0 i * (cross B j 0 * cross B i j) = 1
    rw [hr i j, mul_left_comm (cross B j 0), he, mul_one, mul_comm, he]
  · exact fun i => ⟨cross B 0 i, by rw [show d i = _ from rfl, smul_smul, mul_comm, he, one_smul]⟩
  · intro i k
    change cross B 0 i • ((B i).coord 0 (B i k.succ)) = 0
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      ite_eq_right (Fin.succ_ne_zero k), smul_zero]

/-- In particular this applies in prime dimension over characteristic zero or `p`. -/
theorem prime_marked (hp : Nat.Prime (m + 1)) (hK : CharZero K ∨ CharP K (m + 1))
    (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) (hr : RankOne B) :
    Marked B :=
  rank_one_marked B (prime_count hp rfl hK (off_simple m)) hr

end

end Atr.Drisko
