import AlgebraicLifting.MixedVolume.Hilbert
import AlgebraicLifting.MixedVolume.BlockVolume
import AlgebraicLifting.MixedVolume.VolumeTorusShift

/-! # Interpolation in the lifted fiber

Fix the extra simplex degree before choosing the perturbation. The
matrix of old interpolants on the lifted points reduces to the identity,
so a single simplex works for every lift. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset
open scoped Pointwise

variable {ι K L S : Type} [Field K] [Field L] [Fintype S]

def Interpolates (B : Set (ι → ℝ)) (x : S → ι → K) : Prop :=
  ∀ b : S → K, ∃ p ∈ slice K B, ∀ s, eval (x s) p = b s

theorem lift_interpolates [DecidableEq S] {B : Set (ι → ℝ)}
    (x : S → ι → K) (p : S → MvPolynomial ι K) (hp : ∀ s, p s ∈ slice K B)
    (he : ∀ s t, eval (x s) (p t) = if s = t then 1 else 0)
    (a : PowerSeries K →+* L) (y : S → ι → PowerSeries K)
    (hy : ∀ s i, PowerSeries.constantCoeff (y s i) = x s i) :
    Interpolates B (fun s => a ∘ y s) := by
  let M := Matrix.of fun s t => aeval (y s) (p t)
  have hu : IsUnit M := by
    have hm : PowerSeries.constantCoeff.mapMatrix M = 1 := by
      ext s t
      exact (Core.constant_aeval (hy s) (p t)).trans ((he s t).trans (Matrix.one_apply.symm))
    rw [Matrix.isUnit_iff_isUnit_det,PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det,hm,Matrix.det_one]
    exact isUnit_one
  intro b
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (hu.map a.mapMatrix) b
  let e := a.comp (algebraMap K (PowerSeries K))
  refine ⟨∑ j, c j • MvPolynomial.map e (p j),?_,?_⟩
  · exact (slice L B).sum_mem fun j _ => (slice L B).smul_mem _ (map_slice e (hp j))
  intro s
  rw [map_sum,← congrFun hc s]
  simp only [smul_eval,eval_map,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,
    Matrix.map_apply,M,Matrix.of_apply,aeval_def,eval₂_comp_left,e,mul_comm]

variable [Fintype ι]

/-- A fixed degree in the auxiliary, standard simplex. -/
theorem interpolation_simplex (x : S → ι → K) (hx : Function.Injective x)
    (a : PowerSeries K →+* L) :
    ∃ N : ℕ, ∀ y : S → ι → PowerSeries K,
      (∀ s i, PowerSeries.constantCoeff (y s i) = x s i) →
      Interpolates (blockPoly (fun _ : ι => ()) (fun _ => N)) (fun s => a ∘ y s) := by
  classical
  choose p he using fun t : S => Core.interpolate x hx (fun s => if s = t then 1 else 0)
  let τ := fun _ : ι => ()
  let d (m : ι →₀ ℕ) := ∑ i : {i // τ i = ()}, m i
  let N := univ.sup fun t => (p t).support.sup d
  have hp (t : S) : p t ∈ slice K (blockPoly τ (fun _ => N)) := by
    rw [mem_slice]
    intro m hm
    apply (mem_blockPoly_iff _ _ _).mpr
    rintro ⟨⟩
    exact (le_sup (f := d) hm).trans (le_sup (f := fun u => (p u).support.sup d) (mem_univ t))
  exact ⟨N,fun y hy => lift_interpolates x p hp (fun s t => congrFun (he t) s) a y hy⟩

omit [Fintype S] in
theorem region_multiplier (P : ι → Poly ι) (y : S → ι → L)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, y s i ≠ 0)) (n : ι →₀ ℕ) :
    ∃ q ∈ slice L (region P n), ∀ s, eval (y s) q ≠ 0 := by
  classical
  rcases h with ha | ht
  · have h0 : 0 ∈ region P n := by
      apply (Set.mem_finsetSum _ _ _).mpr
      refine ⟨fun _ => 0,fun {i} _ => ?_,by simp⟩
      simpa using (Set.smul_mem_smul_set (a := (n i : ℝ)) (ha i))
    refine ⟨1,?_,fun _ => by simp⟩
    rw [mem_slice]
    simpa [show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
  obtain ⟨x,hx⟩ := cell_has_lattice P (B := {0}) ⟨0,by ext; simp [embed]⟩ n
  have h0 : ({0} : Set (ι → ℝ)) = 0 := rfl
  rw [cell,h0,zero_add] at hx
  exact ⟨atom L x,atom_mem _ hx,fun s => eval_term_ne _ _ (ht s)⟩

theorem evaluation_bound (P : ι → Poly ι) {B : Set (ι → ℝ)} (hc : IsCompact B)
    {J : Family ι L} (hle : J ≤ space L P B) (y : S → ι → L)
    (hy : ∀ s, Annuls J (y s)) (he : Interpolates B y)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, y s i ≠ 0)) (n : ι →₀ ℕ) :
    Fintype.card S ≤ dimension (space L P B) J n := by
  let E : MvPolynomial ι L →ₐ[L] (S → L) := AlgHom.pi fun s => aeval (y s)
  have heq (s : S) (p) : E p s = eval (y s) p := by
    change aeval (y s) p = _
    simp [aeval_def]
  refine dimension_lower (space_finite L P hc n) hle E.toLinearMap ?_ ?_
  · intro b
    obtain ⟨q,hq,hv⟩ := region_multiplier P y h n
    obtain ⟨p,hp,hm⟩ := he (fun s => b s / eval (y s) q)
    refine ⟨p*q,mul_slice hp hq,?_⟩
    funext s
    rw [AlgHom.toLinearMap_apply,heq,map_mul,hm,div_mul_cancel₀ _ (hv s)]
  intro p hp
  exact funext fun s => (heq s p).trans (hy s _ p hp)

end AlgebraicLifting.MixedVolume
