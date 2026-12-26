import AlgebraicLifting.MinkowskiExist.Propagation
import AlgebraicLifting.LogConcave.PolarAssembly

/-! Equality in Alexandrov–Fenchel for all dimensions and any list of fixed supports in one chamber. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise

open Fan
variable {n : ℕ} {ρ : Type} [Fintype ρ] {D : Chamber (n+1) ρ}
  {x y r w : ρ → ℝ} {F : Fin n → ρ → ℝ}

theorem slots_copy {G : Fin n → Shape (n+2)} (hG : ∀ j, Body (G j)) {P Q : Shape (n+2)}
    (hp : Body P) (hq : Body Q) {s : ℝ} (hs : 0 < s) (z : Fin (n+2) → ℝ) :
    slots G (s • P + {z}) Q = s * slots G P Q := by
  let v : Fin (n+2) → Fin (n+2) → ℝ := Fin.cons z 0
  let A : Fin (n+2) → Shape (n+2) := Fin.cons (s • P) (Fin.cons Q G)
  have e : (Fin.cons (s • P + {z}) (Fin.cons Q G) : Fin (n+2) → Shape (n+2)) =
      (fun j => {v j} + A j) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact add_comm _ _
    exact (zero_add _).symm
  have hm := mixed_smul (cons_bodies (cons_bodies hG hq) hp) 0 hp hs.le
  simp only [Fin.update_cons_zero] at hm
  rw [slots,e,mixedVolume_translate]
  exact hm

/-- Here the dimension is n+2. In particular, all fixed slots may be different. -/
theorem af_eq_iff_simple_all (hx : x ∈ D.C) (hy : y ∈ D.C) (hF : ∀ j, F j ∈ D.C) :
    slots (fun j => D.K (F j)) (D.K x) (D.K y) ^ 2 =
      slots (fun j => D.K (F j)) (D.K x) (D.K x) *
        slots (fun j => D.K (F j)) (D.K y) (D.K y) ↔
      ∃ t : ℝ, 0 < t ∧ ∃ v, D.K x = t • D.K y + {v} := by
  classical
  constructor
  · obtain ⟨p⟩ := chamberPolar D ⟨x,hx⟩
    rw [← Hessian.agrees p hF hx hy,← Hessian.agrees p hF hx hx,← Hessian.agrees p hF hy hy]
    intro he
    obtain ⟨t,ht,hw⟩ := Hessian.equality_kernel p hF hx hy he
    refine ⟨t,ht,?_⟩
    rw [← D.scale_eq hy ht]
    exact Hessian.kernel_translation p hF hx (D.scale hy ht) hw
  rintro ⟨t,ht,v,hv⟩
  have hb : Body (D.K x) := D.body hx
  rw [hv] at hb
  have hG := fun j => D.body (hF j)
  rw [hv,slots_copy hG (D.body hy) (D.body hy) ht,slots_copy hG (D.body hy) hb ht,
    slots_symm _ (D.K y) (t • D.K y + {v}),slots_copy hG (D.body hy) (D.body hy) ht]
  ring

omit [Fintype ρ] in
theorem support_translate (hx : x ∈ D.C) (hy : y ∈ D.C)
    {v : Fin (n+2) → ℝ} (hv : D.K x = D.K y + {v}) (i : ρ) :
    x i - y i = D.L i v := by
  have face {z} (hz : z ∈ D.C) : ∃ u ∈ D.K z, D.L i u = z i := by
    obtain ⟨u,hu,hj⟩ := D.facet hz i
    exact ⟨u,fun j => by by_cases he : j = i; exact he.symm ▸ hu.le; exact (hj j he).le,hu⟩
  obtain ⟨b,hb,hbi⟩ := face hy
  have h : b + v ∈ D.K x := hv.symm ▸ Set.add_mem_add hb (Set.mem_singleton v)
  have h' := h i
  rw [map_add,hbi] at h'
  obtain ⟨a,ha,hai⟩ := face hx
  rw [hv] at ha
  obtain ⟨z,hz,_,rfl,he⟩ := Set.mem_add.mp ha
  rw [← he,map_add] at hai
  linarith only [hz i,h',hai]

namespace Hessian
variable [DecidableEq ρ] (p : ChamberPolar D)

theorem kernel_iff_translation (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C) :
    (∀ z, B p F w z = 0) ↔ ∃ v, ∀ i, D.L i v = w i := by
  constructor
  · intro hw
    obtain ⟨s,hs,hk⟩ := shrink hr w
    obtain ⟨v,hv⟩ := kernel_translation p hF hk hr (by
      intro z
      rw [show r-s • w-r = 0-s • w by abel,shift,hw z,mul_zero,sub_zero]
      unfold B
      exact p.T.map_coord_zero 0 rfl)
    refine ⟨(-s⁻¹) • v,fun i => ?_⟩
    rw [map_smul,smul_eq_mul,← support_translate hk hr hv i,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rintro ⟨v,hv⟩ z
  have h := p.translate (Fin.cons w (Fin.cons z F)) 0 v
  simp only [Fin.update_cons_zero,hv] at h
  exact h

/-- Strict sign on the primitive directions modulo translations in degree one. -/
theorem primitive_negative (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C)
    (hw : B p F w r = 0) (hn : ¬ ∃ v, ∀ i, D.L i v = w i) : B p F w w < 0 := by
  exact lt_of_le_of_ne (nonpos p hF hr hw) fun he =>
    hn ((kernel_iff_translation p hF hr).mp (radical p hF hr hw he))

end Hessian

end AlgebraicLifting.MinkowskiExist
