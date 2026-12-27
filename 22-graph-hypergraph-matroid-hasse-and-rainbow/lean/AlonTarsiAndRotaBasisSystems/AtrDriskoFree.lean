import AlonTarsiAndRotaBasisSystems.AtrDriskoProjectors
import AlonTarsiAndRotaBasisSystems.AtrArrival

/-!
# An unrestricted final basis

Row zero is arbitrary. For every other row take one label, indexed by
zero, to be prescribed in the diagonal column. The matrix of evaluations
of these vectors by the corresponding dual coordinates is required to
have rank one. The unrestricted row does not occur in that condition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m : ℕ} {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

def AlmostMarked (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) : Prop :=
  ∃ σ : Paint m, (∀ i, i ≠ 0 → σ i i = 0) ∧
    ∀ j, ∃ C : Module.Basis (Fin (m + 1)) K V, ∀ i, C i = B i (σ i j)

theorem AlmostMarked.rota {B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V}
    (h : AlmostMarked B) : Atr.Rota B := by
  obtain ⟨σ, _, hσ⟩ := h
  exact ⟨σ, hσ⟩

/-- A single placement of all rows except zero accepts every last basis. -/
def Universal (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) : Prop :=
  ∃ π : Paint m, (∀ i, i ≠ 0 → π i i = 0) ∧
    ∀ X : Module.Basis (Fin (m + 1)) K V, ∃ τ : Paint m,
      (∀ i, i ≠ 0 → τ i = π i) ∧ ∀ j, ∃ C : Module.Basis (Fin (m + 1)) K V,
        ∀ i, C i = (Function.update B 0 X i) (τ i j)

theorem Universal.almost {B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V}
    (h : Universal B) : AlmostMarked B := by
  obtain ⟨π,hπ,h⟩ := h
  obtain ⟨τ,ht,hc⟩ := h (B 0)
  rw [Function.update_eq_self] at hc
  exact ⟨τ,fun i hi => by rw [ht i hi, hπ i hi],hc⟩

def placement (σ : Paint m) : Paint m := fun i => (Equiv.subLeft i).trans (σ i)

theorem unpack (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (E : Module.Basis (Fin (m + 1)) K V)
    (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V)
    (hp : ∀ i, i ≠ 0 → ∀ k, f i (B i k) • d i = if k = 0 then B i k else 0)
    (σ : Paint m) (hσ : ∀ j, (receive (grid m)
      (fun e => LinearMap.toMatrix E E (markedOperators f d e))
      (fun i => E.toMatrix (B i)) σ j).det ≠ 0) :
    (∀ i, i ≠ 0 → placement σ i i = 0) ∧
      ∀ j, ∃ C : Module.Basis (Fin (m + 1)) K V, ∀ i, C i = B i (placement σ i j) := by
  let : Module.Finite K V := Module.Finite.of_basis E
  have hV : Module.finrank K V = m + 1 := (Module.finrank_eq_card_basis E).trans
    (Fintype.card_fin _)
  let v (j k : Fin (m + 1)) :=
    markedOperators f d (j,k) (B (j+k) (σ (j+k) k))
  have hl (j : Fin (m + 1)) : LinearIndependent K (v j) := by
    have he : receive (grid m) (fun e => LinearMap.toMatrix E E (markedOperators f d e))
        (fun i => E.toMatrix (B i)) σ j = E.toMatrix (v j) := by
      ext a b
      exact congrFun (LinearMap.toMatrix_mulVec_repr E E (markedOperators f d (j,b))
        (B (j+b) (σ (j+b) b))) a
    have hn := hσ j
    rw [he, ← Module.Basis.det_apply] at hn
    exact (E.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)).1
  have hj (j : Fin (m + 1)) (h : j ≠ 0) : σ j 0 = 0 := by
    by_contra hn
    have hz : v j 0 = 0 := by
      change markedOperators f d (j,0) (B (j+0) (σ (j+0) 0)) = 0
      rw [markedOperators, ite_eq_left ⟨rfl,h⟩, add_zero, LinearMap.smulRight_apply,
        hp j h, ite_eq_right hn]
    exact (hl j).ne_zero 0 hz
  let π := placement σ
  refine ⟨fun j h => ?_, fun j => ?_⟩
  · change σ j (j-j) = 0
    rw [sub_self, hj j h]
  · let u (i : Fin (m + 1)) := B i (π i j)
    have hu : u ∘ Equiv.addLeft j = v j := by
      funext k
      change B (j+k) (σ (j+k) (j+k-j)) = markedOperators f d (j,k) (B (j+k) (σ (j+k) k))
      rw [add_sub_cancel_left, markedOperators]
      by_cases h : k = 0 ∧ j ≠ 0
      · obtain ⟨rfl,hn⟩ := h
        rw [ite_eq_left ⟨rfl,hn⟩, add_zero, LinearMap.smulRight_apply, hp j hn,
          ite_eq_left (hj j hn)]
      · rw [ite_eq_right h, LinearMap.id_apply]
    have hi : LinearIndependent K u := (linearIndependent_equiv (Equiv.addLeft j)).mp
      (hu.symm ▸ hl j)
    have htop := hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hV])
    exact ⟨Module.Basis.mk hi htop.ge, fun i => Module.Basis.mk_apply _ _ _⟩

theorem universal_normalized (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V) (hd : ∀ i j, f i (d j) = 1)
    (hp : ∀ i, i ≠ 0 → ∀ k, f i (B i k) • d i = if k = 0 then B i k else 0) :
    Universal B := by
  let : Module.Finite K V := Module.Finite.of_basis (B 0)
  have hV : Module.finrank K V = m + 1 := (Module.finrank_eq_card_basis (B 0)).trans
    (Fintype.card_fin _)
  obtain ⟨E,w,hE⟩ := projectors hV f d hd
  obtain ⟨σ,hσ⟩ := hE.universal ht (fun i => E.toMatrix (B i))
    (fun i _ => (E.isUnit_det (B i)).ne_zero)
  have hall (X : Module.Basis (Fin (m+1)) K V) :
      ∃ τ : Paint m, (∀ i, i ≠ 0 → placement τ i = placement σ i) ∧
        (∀ i, i ≠ 0 → placement τ i i = 0) ∧
        ∀ j, ∃ C : Module.Basis (Fin (m+1)) K V, ∀ i,
          C i = (Function.update B 0 X i) (placement τ i j) := by
    obtain ⟨τ,htau,hs⟩ := hσ (E.toMatrix X) (E.isUnit_det X).ne_zero
    have hm : Function.update (fun i => E.toMatrix (B i)) 0 (E.toMatrix X) =
        fun i => E.toMatrix (Function.update B 0 X i) := by
      funext i
      by_cases hi : i = 0
      · subst i; simp
      simp [hi]
    rw [hm] at hs
    refine ⟨τ, fun i hi => by rw [placement, placement, htau i hi], ?_⟩
    exact unpack _ E f d (fun i hi => by rw [Function.update_of_ne hi]; exact hp i hi) τ hs
  obtain ⟨τ,hh,hτ,_⟩ := hall (B 0)
  refine ⟨placement σ, fun i hi => by rw [← hh i hi, hτ i hi], fun X => ?_⟩
  obtain ⟨υ,hu,_,hc⟩ := hall X
  exact ⟨placement υ,hu,hc⟩

/-- The principal submatrix excluding row and column zero has rank one.
The displayed identities use any of its diagonal entries as pivot. -/
def PrefixRankOne (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) : Prop :=
  ∃ r, r ≠ 0 ∧ ∀ i j, i ≠ 0 → j ≠ 0 → cross B i j = cross B i r * cross B r j

theorem universal_rank_one (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (hr : PrefixRankOne B) : Universal B := by
  obtain ⟨r,hr,h⟩ := hr
  let u (i : Fin (m + 1)) := if i = 0 then r else i
  have hu (i : Fin (m + 1)) : u i ≠ 0 := by
    by_cases hi : i = 0 <;> simp [u,hi,hr]
  have he (i : Fin (m + 1)) (hi : i ≠ 0) : cross B i r * cross B r i = 1 :=
    (h i i hi hi).symm.trans (cross_self B i)
  let f (i : Fin (m + 1)) := cross B r (u i) • (B (u i)).coord 0
  let d (i : Fin (m + 1)) := cross B (u i) r • B (u i) 0
  refine universal_normalized B ht f d ?_ ?_
  · intro i j
    change cross B r (u i) • ((B (u i)).coord 0 (cross B (u j) r • B (u j) 0)) = 1
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    change cross B r (u i) * (cross B (u j) r * cross B (u i) (u j)) = 1
    rw [h _ _ (hu i) (hu j), mul_left_comm (cross B (u j) r), he _ (hu j),
      mul_one, mul_comm, he _ (hu i)]
  · intro i hi k
    change (cross B r (u i) • ((B (u i)).coord 0 (B i k))) •
      (cross B (u i) r • B (u i) 0) = _
    rw [show u i = i from ite_eq_right hi, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hk : k = 0
    · rw [hk, ite_eq_left rfl, mul_one, smul_smul, mul_comm, he i hi, one_smul, ite_eq_left rfl]
    · rw [ite_eq_right hk, mul_zero, zero_smul, ite_eq_right hk]

theorem free_rank_one (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (hr : PrefixRankOne B) : AlmostMarked B :=
  (universal_rank_one B ht hr).almost

/-- In particular the last basis need not be known when the marked rows are placed. -/
theorem prime_universal (hp : Nat.Prime (m + 1)) (hK : CharZero K ∨ CharP K (m + 1))
    (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) (hr : PrefixRankOne B) :
    Universal B :=
  universal_rank_one B (prime_count hp rfl hK (off_simple m)) hr

/-- Prime-dimensional assignment with one unrestricted row in either characteristic. -/
theorem prime_free (hp : Nat.Prime (m + 1)) (hK : CharZero K ∨ CharP K (m + 1))
    (B : Fin (m + 1) → Module.Basis (Fin (m + 1)) K V) (hr : PrefixRankOne B) :
    AlmostMarked B :=
  (prime_universal hp hK B hr).almost

end

end Atr.Drisko

