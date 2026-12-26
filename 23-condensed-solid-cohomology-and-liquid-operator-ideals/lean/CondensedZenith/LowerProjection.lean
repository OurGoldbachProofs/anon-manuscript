import CondensedZenith.LowerFaces
import CondensedZenith.LowerTree

/-! Passing from mass coordinates to the compact slice with leading numerator one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset
open scoped Classical

def projectPlane (p : Plane) : Plane :=
  ⟨![p.coeff 1,p.coeff 2,p.coeff 3,-p.rhs],-p.coeff 0⟩
def horizon : Plane := ⟨![0,0,0,1],0⟩
def slice (P : Finset Plane) := insert horizon (P.image projectPlane)
def project (x : Vec) : Vec := ![x 1/x 0,x 2/x 0,x 3/x 0,1/x 0]
def unproject (z : Vec) : Vec := ![1/z 3,z 0/z 3,z 1/z 3,z 2/z 3]

variable {P Q : Finset Plane} {p : Plane} {x z d : Vec}

lemma projectInsert (p : Plane) (P : Finset Plane) :
    slice (insert p P) = insert (projectPlane p) (slice P) := by
  rw [slice,image_insert,insert_comm,slice]

lemma slackProject (p : Plane) (h : 0 < x 0) :
    slack (projectPlane p) (project x) = slack p x / x 0 := by
  simp [slack,pairing,projectPlane,project,Fin.sum_univ_four]
  field_simp
  ring

lemma unprojectProject (h : 0 < x 0) : unproject (project x) = x := by
  funext i
  fin_cases i <;> simp [unproject,project,h.ne']

lemma feasibleSlice (hx : feasible P x) (h : 0 < x 0) :
    feasible (slice P) (project x) := by
  rw [slice,feasibleInsert]
  constructor
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    rw [← sub_nonneg]
    change 0 ≤ slack _ _
    rw [slackProject _ h]
    exact div_nonneg (sub_nonneg.mpr (hx _ hf)) h.le
  simp [slack,horizon,pairing,project,Fin.sum_univ_four,h.le]

lemma pairProjected {p : Plane} (he : p.rhs = pairing p.coeff x) :
    pairing p.coeff (![0,d 0,d 1,d 2] - d 3 • x) =
      pairing (projectPlane p).coeff d := by
  rw [pairingDiff,pairingScale,← he]
  simp [pairing,Fin.sum_univ_four,projectPlane]
  ring

theorem vertexProject (hv : vertex P x) (h : 0 < x 0) :
    vertex (slice P) (project x) := by
  refine ⟨feasibleSlice hv.1 h,?_⟩
  intro d hd
  have he : ![0,d 0,d 1,d 2] - d 3 • x = 0 := by
    apply hv.2
    intro p hp
    rw [pairProjected (mem_filter.mp hp).2]
    apply hd
    rw [tightMember,slackProject _ h,(tightMember.mp hp).2,zero_div,slice]
    exact ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mp hp).1),rfl⟩
  have hz := congrFun he 0
  simp [h.ne'] at hz
  rw [hz,zero_smul,sub_zero] at he
  funext i
  fin_cases i
  · exact congrFun he 1
  · exact congrFun he 2
  · exact congrFun he 3
  exact hz

lemma isolationTransfer (h : noEscape Q) (he : ∀ z, feasible Q z ↔ feasible P z)
    (hv : vertex P z) : vertex Q z := by
  have hq := (he z).mpr hv.1
  refine ⟨hq,?_⟩
  intro d hd
  by_contra hn
  apply hn
  apply hv.2
  intro f hf
  have rule (u : Vec) (hu : nullDir Q z u) (hne : u ≠ 0) :
      0 ≤ pairing f.coeff u := by
    obtain ⟨t,ht,ht',_⟩ := advancing hq hu (h u hne)
    have hp := (he _).mp ht' f (mem_filter.mp hf).1
    rw [onLine,← (mem_filter.mp hf).2,le_add_iff_nonneg_right] at hp
    exact nonneg_of_mul_nonneg_right hp ht
  have hl := rule (-d) (memNull hd) (neg_ne_zero.mpr hn)
  rw [reversePairing,neg_nonneg] at hl
  exact le_antisymm hl (rule d hd hn)

/-- Vertices at infinity require no price checks. Redundant planes may have
been removed from Q. -/
theorem finitePrice {T : ℝ} (hs : startPlanes ⊆ P)
    (h : noEscape Q) (he : ∀ z, feasible Q z ↔ feasible (slice P) z)
    (hc : ∀ z, vertex Q z → 0 < z 3 → T ≤ ∑ i, root (unproject z i)) :
    ∀ m, feasible P m → isolated P m → T ≤ ∑ i, root (m i) := by
  intro m hf hi
  have hm : 0 < m 0 := positivePlanes hs m hf _
  have hv := isolationTransfer h he (vertexProject ⟨hf,hi⟩ hm)
  have hd : 0 < project m 3 := one_div_pos.mpr hm
  simpa only [unprojectProject hm] using hc _ hv hd

end CondensedZenith.Anisotropic
