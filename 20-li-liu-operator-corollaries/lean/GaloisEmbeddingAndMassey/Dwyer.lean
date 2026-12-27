import GaloisEmbeddingAndMassey.Cochains
import GaloisEmbeddingAndMassey.Unitriangular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Dwyer

open Unitriangular Cohomology Matrix

variable {R G : Type*} [CommRing R] [Finite R] {n : ℕ}

omit [Finite R] in
theorem z_comm (t : R) (x : U R n) : x * z t = z t * x :=
  Subtype.ext ((z_right x t).trans (z_left t x).symm)

theorem proj_z (t : R) : proj (z (n := n) t) = 1 := by
  change z t ∈ (proj (n := n)).ker
  rw [exact_centre]
  exact ⟨Multiplicative.ofAdd t,rfl⟩

omit [Finite R] in
theorem translate (a b : R) (x y : U R n) :
    z a * x * (z b * y) = z (a + b) * (x*y) := by
  rw [z_add, mul_assoc, ← mul_assoc x, z_comm, mul_assoc, mul_assoc]

theorem unique_translate {x y : U R n} (h : proj x = proj y) :
    x = z (corner x - corner y) * y := by
  have hm : x / y ∈ Subgroup.center (U R n) := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨t,ht⟩ := (centre_iff _).mp hm
  rw [div_eq_iff_eq_mul] at ht
  rw [ht, corner_z_left]
  simp

/-- Section of the central quotient with zero entry in the top right corner. -/
noncomputable def sec (q : Bar R n) : U R n :=
  let x := (proj_onto q).choose
  z (-corner x) * x

theorem proj_sec (q : Bar R n) : proj (sec q) = q := by
  simp [sec, proj_z, (proj_onto q).choose_spec]

theorem corner_sec (q : Bar R n) : corner (sec q) = 0 := by
  simp [sec, corner_z_left]

theorem sec_unique (x : U R n) (hx : corner x = 0) : sec (proj x) = x := by
  have h := unique_translate (proj_sec (proj x))
  simpa [corner_sec,hx,z_zero] using h

variable [Group G] [TopologicalSpace G] [ContinuousMul G]

abbrev Family (G R : Type*) [TopologicalSpace G] [CommRing R] (n : ℕ) :=
  LocallyConstant G (U R n)

def Valid (A : Family G R n) : Prop :=
  ∀ g h : G, proj (A g * A h) = proj (A (g*h))

def entry (A : Family G R n) (i j : Idx n) : C1 G R :=
  LocallyConstant.map (fun x : U R n => x.val i j) A

def top (A : Family G R n) : C1 G R := LocallyConstant.map corner A

/-- Factor set of an arbitrary lift of a map to the quotient. -/
def defect (A : Family G R n) : C2 G R :=
  ⟨fun p => corner (A p.1 * A p.2) - corner (A (p.1*p.2)),
    ((A.isLocallyConstant.comp_continuous continuous_fst).mul
      (A.isLocallyConstant.comp_continuous continuous_snd) |>.comp corner).sub
      ((A.isLocallyConstant.comp_continuous (continuous_fst.mul continuous_snd)).comp corner)⟩

theorem factor {A : Family G R n} (ha : Valid A) (g h : G) :
    A g * A h = z (defect A (g,h)) * A (g*h) := unique_translate (ha g h)

omit [Finite R] in
theorem factor_unique {x y : U R n} {a b : R} (hxy : x = y)
    (h : z a * x = z b * y) : a = b := by
  rw [hxy] at h
  have e := congrArg corner h
  simpa [corner_z_left] using e

theorem two_cycle {A : Family G R n} (ha : Valid A) : defect A ∈ cycles G R := by
  intro g h k
  apply factor_unique (congrArg A (mul_assoc g h k))
  rw [z_add, z_add, mul_assoc, ← factor ha, ← mul_assoc, ← factor ha, mul_assoc (A g),
    factor ha h k, ← mul_assoc, z_comm, mul_assoc, factor ha g (h*k),
    ← mul_assoc, ← z_add, add_comm (defect A (h,k)), z_add]

def obstruction {A : Family G R n} (ha : Valid A) : H2 G R :=
  cl (defect A) (two_cycle ha)

def shift (A : Family G R n) (t : C1 G R) : Family G R n :=
  LocallyConstant.map z t * A

omit [Finite R] [Group G] [ContinuousMul G] in
theorem shift_eval (A : Family G R n) (t : C1 G R) (g : G) : shift A t g = z (t g) * A g := rfl

omit [Finite R] in
theorem defect_shift (A : Family G R n) (t : C1 G R) :
    defect (shift A t) = defect A - δ t := by
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  change corner (shift A t g * shift A t h) - corner (shift A t (g*h)) =
    corner (A g * A h) - corner (A (g*h)) - (t (g*h) - t g - t h)
  rw [shift_eval, shift_eval, shift_eval, translate, corner_z_left, corner_z_left]
  abel

/-- All locally constant choices of representatives yield the same cohomology class. -/
theorem section_invariance {A B : Family G R n} (ha : Valid A) (hb : Valid B)
    (he : ∀ g, proj (A g) = proj (B g)) : obstruction ha = obstruction hb := by
  have hB : B = shift A (top B - top A) :=
    LocallyConstant.ext fun g => unique_translate (he g).symm
  apply (cl_eq (two_cycle ha) (two_cycle hb)).mpr
  refine ⟨top B - top A, ?_⟩
  rw [congrArg defect hB,defect_shift]
  abel

/-- Every conjugation in the quotient can first be lifted to the full group. -/
theorem conjugation_invariance {A B : Family G R n} (ha : Valid A) (hb : Valid B)
    (q : Bar R n) (he : ∀ g, proj (B g) = q * proj (A g) * q⁻¹) :
    obstruction ha = obstruction hb := by
  obtain ⟨x,rfl⟩ := proj_onto q
  let C := LocallyConstant.map (fun a => x * a * x⁻¹) A
  have ec (g : G) : C g = x * A g * x⁻¹ := rfl
  have f (g h : G) : C g * C h = z (defect A (g,h)) * C (g*h) := by
    rw [ec, ec, ec, mul_assoc, ← mul_assoc x⁻¹, inv_mul_cancel_left,
      ← mul_assoc, mul_assoc x, factor ha, ← mul_assoc, z_comm, mul_assoc, mul_assoc, mul_assoc]
  have hc : Valid C := by
    intro g h
    rw [f, map_mul, proj_z, one_mul]
  have eq : defect A = defect C := by
    apply LocallyConstant.ext
    rintro ⟨g,h⟩
    exact factor_unique rfl ((f g h).symm.trans (factor hc g h))
  have hc' : obstruction ha = obstruction hc := by
    apply (cl_eq (two_cycle ha) (two_cycle hc)).mpr
    exact ⟨0,by rw [eq,sub_self,map_zero]⟩
  refine hc'.trans (section_invariance hc hb ?_)
  intro g
  rw [ec,map_mul,map_mul,map_inv,he]

/-- A continuous solution of the central embedding problem. -/
def Lifts (A : Family G R n) : Prop :=
  ∃ ρ : G →* U R n, IsLocallyConstant ρ ∧ ∀ g, proj (ρ g) = proj (A g)

theorem lift_criterion {A : Family G R n} (ha : Valid A) :
    Lifts A ↔ obstruction ha = 0 := by
  rw [obstruction, cl_eq_zero]
  constructor
  · rintro ⟨ρ,hρ,hp⟩
    let B : Family G R n := ⟨ρ,hρ⟩
    have hB : B = shift A (top B - top A) :=
      LocallyConstant.ext fun g => unique_translate (hp g)
    have hzero : defect B = 0 := by
      apply LocallyConstant.ext
      rintro ⟨g,h⟩
      change corner (ρ g * ρ h) - corner (ρ (g*h)) = 0
      rw [map_mul,sub_self]
    rw [hB,defect_shift,sub_eq_zero] at hzero
    exact ⟨_,hzero.symm⟩
  · rintro ⟨t,ht⟩
    have hom (g h : G) : shift A t (g*h) = shift A t g * shift A t h := by
      have eq := congrArg (fun a : C2 G R => a (g,h)) ht
      change t (g*h) - t g - t h = defect A (g,h) at eq
      rw [shift_eval,shift_eval,shift_eval,translate,factor ha,← mul_assoc,← z_add,← eq]
      congr 2
      abel
    refine ⟨MonoidHom.mk' (shift A t) hom,(shift A t).isLocallyConstant,?_⟩
    intro g
    change proj (shift A t g) = proj (A g)
    rw [shift_eval,map_mul,proj_z,one_mul]

noncomputable def defining (ρ : G →* Bar R n) (hρ : IsLocallyConstant ρ) :
    Family G R n := ⟨sec ∘ ρ,hρ.comp sec⟩

omit [ContinuousMul G] in
theorem defining_valid (ρ : G →* Bar R n) (hρ : IsLocallyConstant ρ) :
    Valid (defining ρ hρ) := by
  intro g h
  change proj (sec (ρ g) * sec (ρ h)) = proj (sec (ρ (g*h)))
  rw [map_mul,proj_sec,proj_sec,proj_sec,map_mul]

theorem central_lift (ρ : G →* Bar R n) (hρ : IsLocallyConstant ρ) :
    (∃ σ : G →* U R n, IsLocallyConstant σ ∧ ∀ g, proj (σ g) = ρ g) ↔
      obstruction (defining_valid ρ hρ) = 0 := by
  rw [← lift_criterion, Lifts]
  have e (g : G) : proj (defining ρ hρ g) = ρ g := proj_sec _
  simp only [e]

end Dwyer
end GaloisEmbeddingAndMassey
