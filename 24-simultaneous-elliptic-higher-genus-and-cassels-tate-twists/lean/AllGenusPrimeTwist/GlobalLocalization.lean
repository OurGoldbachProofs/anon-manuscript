import AllGenusPrimeTwist.ShortPrimeTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Old and new coordinates of the global localization map. Use an adapted
symplectic basis at every place: the local Kummer space is horizontal.
At the fresh place the horizontal coordinate is the valuation. -/
namespace AllGenusPrimeTwist.Localization
open Local Block Twist Matrix
variable {m g : ℕ} {M : Model g m}

structure Chart (M : Model g m) (a : Tag m) where
  unit : Old g m × Fresh g →ₗ[F] Old g m
  newColumns : Fresh g →ₗ[F] Old g m
  freshRow : Old g m × Fresh g →ₗ[F] Fresh g

variable {a : Tag m}

def oldRow (L : Chart M a) : Old g m × Fresh g →ₗ[F] Old g m :=
  ((matrix M a).mulVecLin.comp (LinearMap.fst ..)) +
    L.newColumns.comp (LinearMap.snd ..)

def kernel (L : Chart M a) : Submodule F (Old g m × Fresh g) :=
  LinearMap.ker (oldRow L) ⊓ LinearMap.ker L.freshRow

def Isotropic (L : Chart M a) : Prop :=
  ∀ x y, dotProduct (L.unit x) (oldRow L y) + dotProduct (oldRow L x) (L.unit y) +
    dotProduct x.2 (L.freshRow y) + dotProduct (L.freshRow x) y.2 = 0

def Ramified (L : Chart M a) : Prop :=
  ∀ j, ∃ x, (x,Pi.single j 1) ∈ kernel L

theorem perfect (u : Fresh g) (h : ∀ v, dotProduct u v = 0) : u = 0 := by
  ext i
  simpa using h (Pi.single i 1)

theorem slice (L : Chart M a) (x : Old g m) :
    (x,0) ∈ kernel L ↔ (matrix M a).mulVec x = 0 ∧ L.freshRow (x,0) = 0 := by
  simp [kernel,oldRow]

theorem lift (L : Chart M a) (h : Ramified L) (v : Fresh g) :
    ∃ x, (x,v) ∈ kernel L := by
  choose f hf using h
  let s := ∑ j, v j • (f j,Pi.single j (1 : F))
  have hs : s ∈ kernel L :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ (v j) (hf j))
  have e : s.2 = v := by
    ext i
    simp [s, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  exact ⟨s.1,by rw [← e,Prod.mk.eta]; exact hs⟩

theorem clear (L : Chart M a) (iso : Isotropic L) (ram : Ramified L)
    (x : Old g m) (h : (matrix M a).mulVec x = 0) (v : Fresh g) :
    dotProduct (L.freshRow (x,0)) v = 0 := by
  obtain ⟨y,hy⟩ := lift L ram v
  have hx : oldRow L (x,0) = 0 := by simp [oldRow,h]
  have hv : oldRow L (y,v) = 0 := hy.1
  simpa [hx,hv] using iso (x,0) (y,v)

variable {p : Fin m → ℕ} {N : ℕ}

def arithmetic (L : ∀ a : Tag m, ℕ → Chart M a)
    (iso : ∀ a q, inClass N p a q → Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Ramified (L a q))
    (rank sha : ℤ → ℕ)
    (kummer : ∀ a q, inClass N p a q →
      Module.finrank F (kernel (L a q)) = 2*g + rank (signed a q) + sha (signed a q)) :
    Arithmetic M N p where
  sel a q := kernel (L a q)
  rank := rank
  sha := sha
  residue a q x := (L a q).freshRow (x,0)
  pairing := dotProduct
  perfect := perfect
  localTest a q _ := slice (L a q)
  reciprocity a q hq := clear (L a q) (iso a q hq) (ram a q hq)
  torsion a q hq := lift (L a q) (ram a q hq)
  kummer := kummer

theorem reduction (L : Chart M a) (iso : Isotropic L) (ram : Ramified L) :
    Module.finrank F (kernel L) = 2*g + nullity (matrix M a) := by
  simpa using Bridge.from_local dotProduct perfect (kernel L) (matrix M a)
    (fun x => L.freshRow (x,0)) (slice L) (clear L iso ram) (lift L ram)

end AllGenusPrimeTwist.Localization
