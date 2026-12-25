import Char2Symplectic.DirectedSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Selection
open Matrix
variable {ι κ τ K F E : Type} [Field K] [Fintype ι] [Fintype κ] [AddCommGroup E] [Module K E]
  (X Z : κ → E →ₗ[K] (ι → K)) (B : κ → Matrix ι ι K)

/-- Compress the output at each place before invoking the strict bound.
No global isotropy is needed once a jointly injective row selection is available. -/
theorem compressed [Fintype K] [Fintype τ] (P : κ → (ι → K) →ₗ[K] (τ → K))
    (hr : Fintype.card τ < Fintype.card K)
    (hx : ∀ v, (∀ i, P i (B i *ᵥ X i v) = 0) → v = 0) :
    ∃ z, Success X Z B z := by
  classical
  let Y := fun i => (P i).comp ((B i).mulVecLin.comp (X i))
  obtain ⟨z,hz⟩ := subcritical Y (fun i => (P i).comp (Z i)) (fun _ => 1) hx (by simp) hr
  refine ⟨z,fun v hv => hz v fun i => ?_⟩
  have he := congrArg (P i) (hv i)
  rw [map_add,smul_mulVec,map_smul,map_zero] at he
  rw [smul_mulVec,one_mulVec]
  exact he

variable [Field F] [Fintype F] [CharP K 2] [DecidableEq ι]

/-- For alternating directions a larger finite extension supplies the initial point. -/
theorem alternating [Fintype K] (f : F →+* K)
    (hs : ∀ u v, ∑ i, (X i u ⬝ᵥ Z i v + Z i u ⬝ᵥ X i v) = 0)
    (hx : ∀ v, (∀ i, X i v = 0) → v = 0)
    (hb : ∀ i, (B i)ᵀ = B i) (hd : ∀ i j, B i j j = 0)
    (hB : ∀ i, (B i).det ≠ 0)
    (hr : Fintype.card ι ≤ Fintype.card F) (hk : Fintype.card ι < Fintype.card K) :
    ∃ a : κ → F, Success X Z B (f ∘ a) := by
  apply (transfer X Z B (fun _ _ => 0) f hs hb (by simp [hd]) hr).mp
  obtain ⟨z,hz⟩ := subcritical X Z B hx hB hk
  refine ⟨z,fun v hv => hz v fun i => ?_⟩
  have he : vecMulVec (fun _ : ι => (0 : K)) (fun _ : ι => (0 : K)) = 0 := by
    ext; simp [vecMulVec]
  simpa only [bend,he,smul_zero,add_zero] using hv i

/-- Transfer of an arbitrary rank witness, including a nontrivial kernel. -/
theorem preserveSubspace (f : F →+* K) (d : κ → ι → K)
    (hs : ∀ u v, ∑ i, (X i u ⬝ᵥ Z i v + Z i u ⬝ᵥ X i v) = 0)
    (hb : ∀ i, (B i)ᵀ = B i) (hd : ∀ i j, d i j ^ 2 = B i j j)
    (hr : Fintype.card ι ≤ Fintype.card F) (L : Submodule K E)
    (z : κ → K) (hz : ∀ v ∈ L,
      (∀ i, Z i v + bend (Fintype.card F) (B i) (d i) (z i) *ᵥ X i v = 0) → v = 0) :
    ∃ a : κ → F, ∀ v ∈ L, (∀ i, Z i v + (f (a i) • B i) *ᵥ X i v = 0) → v = 0 := by
  obtain ⟨a,h⟩ := (transfer (fun i => (X i).comp L.subtype)
    (fun i => (Z i).comp L.subtype) B d f (fun u v => hs u v) hb hd hr).mp
      ⟨z, fun v hv => Subtype.ext (hz v v.property hv)⟩
  exact ⟨a,fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ he)⟩

end Char2Symplectic.Selection
