import TwistCompatibility.Elliptic.Boundary.Decode

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

open Module

theorem vec_all : Function.Bijective (fun i : Fin 256 => vec i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Fin.ext (vec_inj x.isLt y.isLt h),?_⟩
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

theorem sorted_three (s : Finset ℕ) (h : s.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ s = {x,y,z} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hyz with g | g
    · exact ⟨x,y,z,h,g,rfl⟩
    rcases lt_or_gt_of_ne hxz with i | i
    · exact ⟨x,z,y,i,g,by ext; simp; tauto⟩
    · exact ⟨z,x,y,i,h,by ext; simp; tauto⟩
  · rcases lt_or_gt_of_ne hxz with g | g
    · exact ⟨y,x,z,h,g,by ext; simp; tauto⟩
    rcases lt_or_gt_of_ne hyz with i | i
    · exact ⟨y,z,x,i,g,by ext; simp; tauto⟩
    · exact ⟨z,y,x,i,h,by ext; simp; tauto⟩

def codesOf (W : Isotropic 2) : Finset ℕ := by
  classical
  exact (Finset.range 256).filter (fun x => vec x ∈ W.val)

theorem codes_mem (W : Isotropic 2) (x : ℕ) :
    x ∈ codesOf W ↔ x < 256 ∧ vec x ∈ W.val := by classical simp [codesOf]

theorem codes_card (W : Isotropic 2) : (codesOf W).card = 4 := by
  have hb : Set.InjOn vec (codesOf W : Set ℕ) :=
    fun x hx y hy => vec_inj ((codes_mem W x).mp hx).1 ((codes_mem W y).mp hy).1
  have he : ((codesOf W).image vec : Set V) = (W.val : Set V) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact ((codes_mem W x).mp hx).2
    · intro hv
      obtain ⟨x,rfl⟩ := vec_all.surjective v
      exact Finset.mem_image.mpr ⟨_,(codes_mem W x.val).mpr ⟨x.isLt,hv⟩,rfl⟩
  have hs := congrArg Set.ncard he
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn hb,number_subspace,W.property.1] at hs
  exact hs

theorem canonical (W : Isotropic 2) : ∃ x y : ℕ, 0 < x ∧ x < y ∧ y < (x ^^^ y) ∧
    codesOf W = {0,x,y,x ^^^ y} := by
  have h0 : 0 ∈ codesOf W := (codes_mem W _).mpr ⟨by decide, by rw [vec_zero];exact W.val.zero_mem⟩
  have hh : ((codesOf W).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0,codes_card]
  obtain ⟨x,y,z,hxy,hyz,hs⟩ := sorted_three _ hh
  have hx : x ∈ (codesOf W).erase 0 := by rw [hs];simp
  have hy : y ∈ (codesOf W).erase 0 := by rw [hs];simp
  obtain ⟨hx0,hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hy0,hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hbx,hvx⟩ := (codes_mem W x).mp hx'
  obtain ⟨hby,hvy⟩ := (codes_mem W y).mp hy'
  have hn : x ^^^ y ≠ 0 := by
    intro he
    have ht := congrArg (fun v => x ^^^ v) he
    simp at ht
    omega
  have ha : x ^^^ y ∈ (codesOf W).erase 0 := by
    refine Finset.mem_erase.mpr ⟨hn,(codes_mem W _).mpr ⟨Nat.xor_lt_two_pow (n := 8) hbx hby,?_⟩⟩
    rw [vec_xor]
    exact W.val.add_mem hvx hvy
  rw [hs] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with h | h | h
  · have ht := congrArg (fun v => x ^^^ v) h
    simp at ht
    contradiction
  · have ht := congrArg (fun v => v ^^^ y) h
    simp at ht
    contradiction
  · subst z
    exact ⟨x,y,Nat.pos_of_ne_zero hx0,hxy,hyz,by rw [← hs,Finset.insert_erase h0]⟩

theorem codes_exact (W : Isotropic 2) (x y : ℕ) (h : codesOf W = {0,x,y,x ^^^ y}) :
    imageSet (0 :: triple x y) = (W.val : Set V) := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    apply ((codes_mem W z).mp ?_).2
    rw [h]
    simpa [triple] using hz
  · intro hv
    obtain ⟨i,rfl⟩ := vec_all.surjective v
    refine ⟨i.val,?_,rfl⟩
    have hi := (codes_mem W i.val).mpr ⟨i.isLt,hv⟩
    rw [h] at hi
    simpa [triple] using hi

end TwistCompatibility.Elliptic.Boundary
