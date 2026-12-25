import TwistCompatibility.Elliptic.Boundary.Decode

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

def Shape (s : Codes) :=
  ∀ x ∈ 0 :: s, ∀ y ∈ 0 :: s, x ^^^ y ∈ 0 :: s ∧ ox x y = false

theorem shapeSpace (s : Codes) (h : Shape s) :
    ∃ U : Submodule F V, (∀ v, v ∈ U ↔ ∃ w ∈ 0 :: s, v = vec w) ∧
      ∀ x ∈ U, ∀ y ∈ U, form x y = 0 := by
  have hc : closed (0 :: s) := by
    refine ⟨⟨0,by simp,vec_zero⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,(h x hx y hy).1,vec_xor _ _⟩
  have hm (v : V) : v ∈ localSpace (0 :: s) ↔ ∃ w ∈ 0 :: s, v = vec w := by
    change v ∈ (localSpace (0 :: s) : Set V) ↔ _
    rw [localSpace_eq _ hc]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  refine ⟨_,hm,?_⟩
  intro v hv u hu
  obtain ⟨x,hx,rfl⟩ := (hm _).mp hv
  obtain ⟨y,hy,rfl⟩ := (hm _).mp hu
  rw [ox_eq,(h x hx y hy).2]
  rfl

theorem shapeFirst :
    ∀ T ∈ firstTests.map (fun t => t.map (fun s => s.erase 0)), ∀ s ∈ T, Shape s := by
  unfold Shape
  decide +kernel

theorem shapePlane (s : Codes) (hs : s ∈ planes) : Shape s := by
  obtain ⟨x,_,y,_,rfl,_,ho⟩ := plane_valid s hs
  intro a ha b hb
  constructor
  · simp [triple] at ha hb ⊢
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      simp [Nat.xor_comm]
  · simp only [eligible,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ho
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [ox]
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [ox]
    exact ho.1.1 a ha b hb

theorem testSpace {T : Profile} {s : Codes} (ht : T ∈ fullTests) (hs : s ∈ T) :
    ∃ U : Submodule F V, (∀ v, v ∈ U ↔ ∃ w ∈ 0 :: s, v = vec w) ∧
      ∀ x ∈ U, ∀ y ∈ U, form x y = 0 := by
  apply shapeSpace
  rcases List.mem_append.mp ht with ht|ht
  · exact shapeFirst T ht s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain rfl := List.mem_singleton.mp hs
  exact shapePlane _ ha

theorem lineSpace :
    ∃ U : Submodule F V, (∀ v, v ∈ U ↔ ∃ w ∈ 0 :: ([36] : Codes), v = vec w) ∧
      ∀ x ∈ U, ∀ y ∈ U, form x y = 0 :=
  shapeSpace [36] (by unfold Shape; decide +kernel)

end TwistCompatibility.Elliptic.Boundary
