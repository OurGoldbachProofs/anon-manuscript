import CondensedZenith.LowerVertex

/-! Tight coordinates and maximization on the faces of a bounded polyhedron. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def slack (p : Plane) (x : Vec) := pairing p.coeff x - p.rhs
def vertex (P : Finset Plane) (x : Vec) := feasible P x ∧ isolated P x
def noEscape (P : Finset Plane) := ∀ d : Vec, d ≠ 0 → ∃ p ∈ P, pairing p.coeff d < 0
def nullDir (P : Finset Plane) (x d : Vec) := ∀ f ∈ tight P x, pairing f.coeff d = 0

lemma pairingDiff (a x y : Vec) : pairing a (x-y) = pairing a x-pairing a y := by
  simp [pairing,mul_sub,sum_sub_distrib]

lemma pairingScale (a d : Vec) (s : ℝ) : pairing a (s • d) = s*pairing a d := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {P : Finset Plane} {p : Plane} {x y d : Vec}

lemma feasibleInsert : feasible (insert p P) x ↔ feasible P x ∧ 0 ≤ slack p x := by
  simp [feasible,slack,sub_nonneg,and_comm]

lemma tightMember : p ∈ tight P x ↔ p ∈ P ∧ slack p x = 0 := by
  rw [tight,mem_filter,slack,sub_eq_zero,eq_comm]

lemma memNull (h : nullDir P x d) : nullDir P x (-d) := by
  intro f hf
  rw [reversePairing,h _ hf,neg_zero]

lemma isolation (h : isolated (insert p P) x) (hd : nullDir P x d)
    (hp : slack p x = 0 → pairing p.coeff d = 0) : d = 0 := by
  apply h
  intro f hf
  rw [tightMember] at hf
  rcases mem_insert.mp hf.1 with rfl|hm
  · exact hp hf.2
  exact hd f (tightMember.mpr ⟨hm,hf.2⟩)

lemma nullInsert (hd : nullDir (insert p P) x d) :
    nullDir P x d ∧ (slack p x = 0 → pairing p.coeff d = 0) := by
  constructor
  · intro f hf
    rw [tightMember] at hf
    exact hd f (tightMember.mpr ⟨mem_insert_of_mem hf.1,hf.2⟩)
  exact fun h => hd p (tightMember.mpr ⟨mem_insert_self _ _,h⟩)

lemma tightRank (h : isolated P x) : 4 ≤ (tight P x).card := by
  let A : Vec →ₗ[ℝ] (↥(tight P x) → ℝ) :=
    { toFun := fun v f => pairing f.val.coeff v
      map_add' := by
        intro u v
        funext f
        simp [pairing,mul_add,sum_add_distrib]
      map_smul' := by
        intro c v
        funext f
        exact pairingScale _ _ _ }
  have hi : Function.Injective A := by
    intro u v hu
    apply sub_eq_zero.mp
    apply h
    intro f hf
    rw [pairingDiff,sub_eq_zero]
    exact congrFun hu ⟨f,hf⟩
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Vec,I,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using hr

lemma oldRank (h : isolated (insert p P) x) : 3 ≤ (tight P x).card := by
  have hs : tight (insert p P) x ⊆ insert p (tight P x) := by
    intro g hg
    rw [tightMember] at hg
    rcases mem_insert.mp hg.1 with rfl|hf
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (tightMember.mpr ⟨hf,hg.2⟩)
  have hn := (tightRank h).trans ((card_le_card hs).trans (card_insert_le _ _))
  omega

lemma noEscapeInsert (h : noEscape P) (f : Plane) : noEscape (insert f P) := by
  intro v hv
  obtain ⟨p,hp,ht⟩ := h v hv
  exact ⟨p,mem_insert_of_mem hp,ht⟩

/-- Maximize a linear form on the smallest face containing a given point. -/
theorem faceMaximum (hp : noEscape P) (hx : feasible P x) (a : Vec) :
    ∃ z, vertex P z ∧ tight P x ⊆ tight P z ∧ pairing a x ≤ pairing a z := by
  let good (z : Vec) :=
    feasible P z ∧ tight P x ⊆ tight P z ∧ pairing a x ≤ pairing a z
  let S := P.powerset.filter fun A => ∃ z, good z ∧ A = tight P z
  have mem {z} (hz : good z) : tight P z ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),z,hz,rfl⟩
  have hg : good x := ⟨hx,Finset.Subset.refl _,le_rfl⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image S Finset.card ⟨_,mem hg⟩
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hA).2
  refine ⟨y,⟨hy.1,?_⟩,hy.2⟩
  have rules (u : Vec) (hu : nullDir P y u) (hne : u ≠ 0) (hl : 0 ≤ pairing a u) :
      False := by
    obtain ⟨t,ht,ht',hs⟩ := advancing hy.1 hu (hp u hne)
    have hq : good (linePoint y u t) := by
      refine ⟨ht',hy.2.1.trans hs.1,?_⟩
      rw [onLine]
      exact hy.2.2.trans (le_add_of_nonneg_right (mul_nonneg ht.le hl))
    exact (not_lt.mpr (hmax _ (mem hq))) (card_lt_card hs)
  intro u hu
  by_contra hne
  rcases le_total 0 (pairing a u) with h|h
  · exact rules u hu hne h
  exact rules (-u) (memNull hu) (neg_ne_zero.mpr hne)
    (by rw [reversePairing]; exact neg_nonneg.mpr h)

/-- When no vertex violates a new inequality it can be discarded, including
its incidence bits. -/
theorem redundantCut (hp : noEscape P) (h : ∀ z, vertex P z → 0 ≤ slack p z) :
    ∀ z, feasible (insert p P) z ↔ feasible P z := by
  intro z
  rw [feasibleInsert]
  refine and_iff_left_of_imp ?_
  intro hz
  obtain ⟨u,hu,_,hl⟩ := faceMaximum hp hz (-p.coeff)
  have rev (v : Vec) : pairing (-p.coeff) v = -pairing p.coeff v := by
    simp [pairing,sum_neg_distrib]
  rw [rev,rev] at hl
  have HH := h u hu
  unfold slack at HH ⊢
  linarith only [hl,HH]

end CondensedZenith.Anisotropic
