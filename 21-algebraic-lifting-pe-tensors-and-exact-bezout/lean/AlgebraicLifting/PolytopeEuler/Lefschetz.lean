import AlgebraicLifting.PolytopeEuler.Pairing

/-! Lefschetz reduction in the volume pairing. Multiplication by the
support vector freezes a free argument at that vector. The difference
of two consecutive h-numbers is the cokernel dimension minus the
kernel dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar
namespace Star

variable {d : ℕ}
variable {s a t : Finset (Fin d → ℝ)} {o : (Fin d → ℝ)}


open Cap Function
variable {B : TopFan s o} {x : V d} {q : U d}

variable {I J K : Finset (Idx d)}

def freeze (B : TopFan s o) (hJ : J ⊆ slots d) (W : B.Test) : B.Test := by
  refine ⟨J.piecewise (fun _ => B.h) W.val,?_⟩
  obtain ⟨i,hi,he⟩ := W.property
  exact ⟨i,hi,by rw [piecewise_eq_of_notMem _ _ _ (slot_zero hJ),he]⟩

def evaluate (B : TopFan s o) (hJ : J ⊆ slots d) : (B.Test → ℝ) →ₗ[ℝ] (B.Test → ℝ) where
  toFun f := f ∘ freeze B hJ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_entry (p : ChamberPolar B.D) (h : I ⊆ J) (hJ : J ⊆ slots d)
    (A : Tuple d (Index s)) :
    evaluate B hJ (entry p I A) = entry p J (I.piecewise A (fun _ => B.h)) := by
  funext W
  change p.T (I.piecewise A (J.piecewise (fun _ => B.h) W.val)) =
    p.T (J.piecewise (I.piecewise A (fun _ => B.h)) W.val)
  apply congrArg p.T
  funext i
  by_cases hi : i ∈ I
  · simp only [piecewise_eq_of_mem _ _ _ hi,piecewise_eq_of_mem _ _ _ (h hi)]
  simp only [piecewise_eq_of_notMem _ _ _ hi]
  by_cases hj : i ∈ J <;> simp [piecewise,hj,hi]

theorem evaluate_mem (p : ChamberPolar B.D) (g : Direction B q)
    (h : I ⊆ J) (hJ : J ⊆ slots d) :
    rowSpace p I q ≤ Submodule.comap (evaluate B hJ) (rowSpace p J q) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  unfold standardRow
  rw [evaluate_entry p h hJ]
  exact entry_mem p g.down g.trans (slot_zero hJ) _

def multiply (p : ChamberPolar B.D) (g : Direction B q) (h : I ⊆ J) (hJ : J ⊆ slots d) :
    rowSpace p I q →ₗ[ℝ] rowSpace p J q :=
  (evaluate B hJ).restrict (fun _ hv => evaluate_mem p g h hJ hv)

theorem multiply_comp (p : ChamberPolar B.D) (g : Direction B q)
    (h : I ⊆ J) (h' : J ⊆ K) (hK : K ⊆ slots d) :
    multiply p g (Subset.trans h h') hK =
      (multiply p g h' hK).comp (multiply p g h (Subset.trans h' hK)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext W
  change x.val (freeze B hK W) = x.val (freeze B (Subset.trans h' hK) (freeze B hK W))
  apply congrArg x.val
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ J
  · simp [freeze,piecewise,hi,h' hi]
  simp [freeze,piecewise,hi]

theorem finite_rows (p : ChamberPolar B.D) (q : U d) (I : Finset (Idx d)) :
    Module.Finite ℝ (rowSpace (B := B) p I q) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (standardRow p I q))

open scoped QuotientGroup

theorem g_identity (c : Context s o) (p : ChamberPolar B.D) (gq : Direction B q)
    (h : I ⊆ J) (hJ : J ⊆ slots d) (he : J.card = I.card + 1) :
    g s J.card =
      (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p gq h hJ)) : ℤ) -
      (finrank ℝ (LinearMap.ker (multiply p gq h hJ)) : ℤ) := by
  let _ := finite_rows p q I
  let _ := finite_rows p q J
  have h₁ := (multiply p gq h hJ).finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_quotient_add_finrank (LinearMap.range (multiply p gq h hJ))
  rw [g_pos_index (by omega),show J.card - 1 = I.card by omega,← hilbert_function c gq hJ p,
    ← hilbert_function c gq (Subset.trans h hJ) p]
  omega

/-- Strong Lefschetz in degree k is injectivity from k to d-k. -/
def StrongLefschetz (p : ChamberPolar B.D) (g : Direction B q) : Prop :=
  ∀ (I K : Finset (Idx d)) (h : I ⊆ K) (hK : K ⊆ slots d), I.card + K.card = d →
    Injective (multiply p g h hK)

theorem first_factor_injective (p : ChamberPolar B.D) (g : Direction B q)
    (hl : StrongLefschetz p g) (h : I ⊆ J) (hJ : J ⊆ slots d)
    (he : I.card + J.card ≤ d) : Injective (multiply p g h hJ) := by
  obtain ⟨K,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq (n := d - I.card) hJ
    (by omega) (by rw [slots_card]; omega)
  have hi := hl I K (Subset.trans h h₁) h₂ (by omega)
  rw [multiply_comp p g h h₁ h₂] at hi
  exact fun x y e => hi (congrArg (multiply p g h₁ h₂) e)

/-- Under Lefschetz, the g-numbers are the Hilbert function of the
quotient by the support class through the middle degree. -/
theorem g_quotient (c : Context s o) (p : ChamberPolar B.D) (gq : Direction B q)
    (hl : StrongLefschetz p gq) (h : I ⊆ J) (hJ : J ⊆ slots d)
    (he : J.card = I.card + 1) (hk : J.card ≤ d / 2) :
    g s J.card = (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p gq h hJ)) : ℤ) := by
  have hi := first_factor_injective p gq hl h hJ (by omega)
  rw [g_identity c p gq h hJ he,LinearMap.ker_eq_bot.mpr hi,finrank_bot,Nat.cast_zero,sub_zero]

theorem lefschetz_reduction (c : Context s o) (p : ChamberPolar B.D) (g : Direction B q)
    (hl : StrongLefschetz p g) {k : ℕ} (hk : k < d / 2) : h s k ≤ h s (k+1) := by
  obtain ⟨J,hJ,hk'⟩ := exists_subset_card_eq (s := slots d)
    (show k+1 ≤ (slots d).card by rw [slots_card]; omega)
  obtain ⟨I,hI,hk''⟩ := exists_subset_card_eq (show k ≤ J.card by omega)
  let _ := finite_rows p q J
  have hi := first_factor_injective p g hl hI hJ (by omega)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  have hf := hilbert_function c g hJ p
  have hf' := hilbert_function c g (Subset.trans hI hJ) p
  rw [hk'] at hf
  rw [hk''] at hf'
  rw [← hf,← hf']
  exact_mod_cast he

end Star
end AlgebraicLifting.PolytopeEuler

