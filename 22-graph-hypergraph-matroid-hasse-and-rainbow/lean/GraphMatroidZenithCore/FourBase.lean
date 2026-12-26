import GraphMatroidUltimateCore.FourException
import GraphMatroidApexCore.OddFour

namespace GraphMatroidZenith
open GraphMatroidApex GraphMatroidUltimate Equiv

abbrev FBlock (R : Type*) := Quad (Quad R)
abbrev FPerm := Perm (Fin 4)

variable {F : Type*} [Field F]

def fMove (B : FBlock F) (p : FPerm) : FBlock F := fun i => B (p i)
def fVol (B : FBlock F) := volume (B 0) (B 1) (B 2) (B 3)
def fWt (B : FBlock F) := weight (B 0) (B 1) (B 2) (B 3)
def fEnd (B D : FBlock F) :=
  endDet (B 0) (B 1) (B 2) (B 3) (D 0) (D 1) (D 2) (D 3)

def fGenerator (B : FBlock F) (p q : FPerm) : FBlock F → F :=
  fun D => fEnd (fMove B p) (fMove D q)

def fSpan (B : FBlock F) : Prop :=
  ∀ S : Submodule F (FBlock F → F), (∀ p q, fGenerator B p q ∈ S) → fVol ∈ S

def fZeros (B : FBlock F) := ∀ p : FPerm, fWt (fMove B p) = 0
def fGoal (B : FBlock F) :=
  fVol B ≠ 0 → fZeros B → (∃ t : F, t^2 + t + 1 = 0) ∧ fSpan B

def fCoord (B : FBlock F) (p : FPerm) : FBlock F := fun i j => B i (p j)
def fScale (B : FBlock F) (s : Quad F) : FBlock F := fun i j => s i * B i j
def fDiag (B : FBlock F) (s : Quad F) : FBlock F := fun i j => s j * B i j
def fProd (s : Quad F) : F := s 0 * s 1 * s 2 * s 3

theorem fProd_ne (s : Quad F) (h : ∀ i, s i ≠ 0) : fProd s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (h _) (h _)) (h _)) (h _)

theorem fSpan_scale (S : Submodule F (FBlock F → F)) {g : FBlock F → F}
    {a : F} (ha : a ≠ 0) (h : (fun D => a * g D) ∈ S) : g ∈ S := by
  change a • g ∈ S at h
  simpa [smul_smul, ha] using S.smul_mem a⁻¹ h

theorem fSpan_iff (B : FBlock F) :
    fSpan B ↔ fVol ∈ Submodule.span F (Set.range fun r : FPerm × FPerm =>
      fGenerator B r.1 r.2) := by
  constructor
  · exact fun h => h _ fun p q => Submodule.subset_span ⟨(p,q),rfl⟩
  · exact fun h S hS => Submodule.span_le.mpr (by rintro _ ⟨⟨p,q⟩,rfl⟩; exact hS p q) h

theorem fTransport (B C : FBlock F) (H : fSpan C) (T : FBlock F → FBlock F) (a : F)
    (ha : a ≠ 0) (hv : ∀ D, fVol (T D) = a * fVol D)
    (hg : ∀ p q, ∃ r s c, ∀ D, fGenerator C p q (T D) = c * fGenerator B r s D) :
    fSpan B := by
  intro S hS
  let L : (FBlock F → F) →ₗ[F] (FBlock F → F) :=
    { toFun := fun g D => g (T D)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply fSpan_scale S ha
  rw [show (fun D => a * fVol D) = L fVol from funext fun D => (hv D).symm]
  apply H (S.comap L)
  intro p q
  obtain ⟨r,s,c,h⟩ := hg p q
  change L (fGenerator C p q) ∈ S
  rw [show L (fGenerator C p q) = c • (fGenerator B r s) from funext h]
  exact S.smul_mem c (hS r s)

theorem fScale_vol (B : FBlock F) (s : Quad F) :
    fVol (fScale B s) = fProd s * fVol B := by
  unfold fVol fScale fProd volume
  ring

theorem fScale_wt (B : FBlock F) (s : Quad F) :
    fWt (fScale B s) = fProd s * fWt B := by
  unfold fWt fScale fProd weight
  ring

set_option maxHeartbeats 4000000 in
theorem fScale_end (B D : FBlock F) (s : Quad F) :
    fEnd (fScale B s) D = fProd s * fEnd B D := by
  unfold fEnd fScale fProd endDet
  ring

theorem fDiag_vol (B : FBlock F) (s : Quad F) :
    fVol (fDiag B s) = fProd s * fVol B := by
  unfold fVol fDiag fProd volume
  ring

theorem fDiag_wt (B : FBlock F) (s : Quad F) :
    fWt (fDiag B s) = fProd s * fWt B := by
  unfold fWt fDiag fProd weight
  ring

set_option maxHeartbeats 5000000 in
theorem fDiag_end (B D : FBlock F) (s : Quad F) :
    fEnd (fDiag B s) (fDiag D s) = (fProd s)^2 * fEnd B D := by
  unfold fEnd fDiag fProd endDet
  ring

theorem fGoal_scale (B : FBlock F) (s : Quad F) (hs : ∀ i, s i ≠ 0)
    (h : fGoal (fScale B s)) : fGoal B := by
  intro hv hz
  specialize h (by rw [fScale_vol]; exact mul_ne_zero (fProd_ne s hs) hv) (by
    intro p
    change fWt (fScale (fMove B p) (fun i => s (p i))) = 0
    rw [fScale_wt, hz, mul_zero])
  refine ⟨h.1, fTransport B _ h.2 id 1 one_ne_zero (by simp) ?_⟩
  exact fun p q => ⟨p,q,fProd fun i => s (p i),fun D => fScale_end _ _ _⟩

theorem fGoal_diag (B : FBlock F) (s : Quad F) (hs : ∀ i, s i ≠ 0)
    (h : fGoal (fDiag B s)) : fGoal B := by
  intro hv hz
  specialize h (by rw [fDiag_vol]; exact mul_ne_zero (fProd_ne s hs) hv) (by
    intro p
    change fWt (fDiag (fMove B p) s) = 0
    rw [fDiag_wt, hz, mul_zero])
  refine ⟨h.1, fTransport B _ h.2 (fun D => fDiag D s) (fProd s) (fProd_ne s hs)
    (fun D => fDiag_vol D s) ?_⟩
  exact fun p q => ⟨p,q,_,fun D => fDiag_end (fMove B p) (fMove D q) s⟩

end GraphMatroidZenith
