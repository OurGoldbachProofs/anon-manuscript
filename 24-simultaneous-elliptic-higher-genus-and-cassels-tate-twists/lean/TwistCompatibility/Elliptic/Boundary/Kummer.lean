import TwistCompatibility.Elliptic.Boundary.Meaning
import TwistCompatibility.Elliptic.Boundary.ProfileCheck

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

open Submodule Module

theorem vec_zero : vec 0 = 0 := by
  funext x
  simp [vec,bit]

theorem vec_xor (x y : ℕ) : vec (x ^^^ y) = vec x + vec y := by
  funext i
  simp [vec,bit_xor]

/-- Each generator adjoins one coset unless already present. -/
theorem image_adjoin (x : ℕ) (s : Codes) (v : V) (h : s.contains x = false) :
    v ∈ imageSet (adjoin x s) ↔ v ∈ imageSet s ∨ ∃ u ∈ imageSet s, u + vec x = v := by
  simp only [adjoin,h,Bool.false_eq_true,↓reduceIte]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact Or.inl ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact Or.inr ⟨_,⟨z,hz,rfl⟩,(vec_xor z x).symm⟩
  · rintro (⟨y,hy,rfl⟩ | ⟨_,⟨y,hy,rfl⟩,rfl⟩)
    · exact ⟨y,List.mem_append.mpr (Or.inl hy),rfl⟩
    · exact ⟨y ^^^ x,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,hy,rfl⟩)),vec_xor _ _⟩

def closed (s : Codes) : Prop :=
  0 ∈ imageSet s ∧ ∀ x ∈ imageSet s, ∀ y ∈ imageSet s, x+y ∈ imageSet s

theorem closed_adjoin (x : ℕ) (s : Codes) (h : closed s) : closed (adjoin x s) := by
  by_cases hx : s.contains x = false
  · constructor
    · exact (image_adjoin x s _ hx).mpr (Or.inl h.1)
    intro u hu v hv
    rw [image_adjoin x s _ hx] at hu hv ⊢
    rcases hu with hu | ⟨y,hy,rfl⟩ <;> rcases hv with hv | ⟨z,hz,rfl⟩
    · exact Or.inl (h.2 _ hu _ hv)
    · exact Or.inr ⟨_,h.2 _ hu _ hz,add_assoc _ _ _⟩
    · exact Or.inr ⟨_,h.2 _ hy _ hv,add_right_comm _ _ _⟩
    · have hz0 : vec x + vec x = 0 := by
        funext i
        exact CharTwo.add_self_eq_zero (vec x i)
      rw [add_add_add_comm, hz0, add_zero]
      exact Or.inl (h.2 _ hy _ hz)
  · have ht : s.contains x = true := by cases hv : s.contains x <;> simp_all
    simp only [adjoin,ht,↓reduceIte]
    exact h

theorem closed_span (l : Codes) : closed (l.foldr adjoin [0]) := by
  induction l with
  | nil =>
    simp [closed,imageSet,vec_zero]
  | cons x xs ih => exact closed_adjoin x _ ih

def localSpace (s : Codes) : Submodule F V := span F (imageSet s)

theorem localSpace_eq (s : Codes) (h : closed s) : (localSpace s : Set V) = imageSet s := by
  let U : Submodule F V := {
    carrier := imageSet s
    zero_mem' := h.1
    add_mem' := fun hu hv => h.2 _ hu _ hv
    smul_mem' := by
      intro r v hv
      have hb : ∀ a : F, a = 0 ∨ a = 1 := by decide
      rcases hb r with rfl | rfl
      · simpa using h.1
      · simpa using hv }
  exact Set.Subset.antisymm (show localSpace s ≤ U from Submodule.span_le.mpr (Set.Subset.refl _))
    Submodule.subset_span

theorem erased_distinct (s : Codes) : s.eraseDups.Nodup := by
  cases s with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,erased_distinct _⟩
termination_by s.length
decreasing_by
  rw [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem number (s : Codes) (hs : ∀ x ∈ s, x < 256) :
    (imageSet s).ncard = s.eraseDups.length := by
  have h : (s.eraseDups.map vec).Nodup := by
    apply List.Nodup.map_on _ (erased_distinct s)
    intro x hx y hy
    exact vec_inj (hs x (List.mem_eraseDups.mp hx)) (hs y (List.mem_eraseDups.mp hy))
  have he : imageSet s = ((s.eraseDups.map vec).toFinset : Set V) := by
    ext
    simp [imageSet]
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup h,List.length_map]

theorem number_subspace (W : Submodule F V) :
    (W : Set V).ncard = 2 ^ finrank F W := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card W = _
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]

theorem dimension (s : Codes) (hc : closed s) (hs : ∀ x ∈ s, x < 256) (k : ℕ)
    (hn : s.eraseDups.length = 2^k) : finrank F (localSpace s) = k := by
  have ht := number_subspace (localSpace s)
  rw [localSpace_eq s hc,number s hs,hn] at ht
  exact Nat.pow_right_injective (by decide : 1 < 2) ht.symm

theorem orthogonal_codes (s : Codes) (h : pairwiseZero s = true) :
    ∀ v ∈ imageSet s, ∀ w ∈ imageSet s, form v w = 0 := by
  induction s with
  | nil => simp [imageSet]
  | cons x xs ih =>
    simp only [pairwiseZero,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
    have hh (y : ℕ) (hy : y ∈ xs) : form (vec x) (vec y) = 0 := by
      rw [ox_eq, h.1 y hy]
      rfl
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
    · exact alternating _
    · exact hh _ hz'
    · exact alternating.eq_iff.mp (hh _ hy')
    · exact ih h.2 _ ⟨_,hy',rfl⟩ _ ⟨_,hz',rfl⟩


theorem dyadic_bounds (j : Fin 56) (d : ℕ) (hd : d ∈ units) :
    let s := dyadic (j.val / 28) (j.val / 4 % 7 + 1) (2*(j.val%4)+1) d
    (∀ x ∈ s, x < 64) ∧ s.eraseDups.length = 8 ∧ pairwiseZero s = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp dyadic_test _
    (List.mem_range.mpr j.isLt)) d hd
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

theorem local_orthogonal (s : Codes) (hc : closed s)
    (ho : ∀ v ∈ imageSet s, ∀ w ∈ imageSet s, form v w = 0) :
    localSpace s ≤ form.orthogonal (localSpace s) := by
  have he (x : V) (hx : x ∈ localSpace s) : x ∈ imageSet s := by
    rw [← localSpace_eq s hc]
    exact hx
  exact fun x hx y hy => ho _ (he y hy) _ (he x hx)

theorem dyadic_kummer (j : Fin 56) (d : ℕ) (hd : d ∈ units) :
    let s := dyadic (j.val / 28) (j.val / 4 % 7 + 1) (2*(j.val%4)+1) d
    finrank F (localSpace s) = 3 ∧ localSpace s ≤ form.orthogonal (localSpace s) := by
  obtain ⟨hb,hn,ho⟩ := dyadic_bounds j d hd
  exact ⟨dimension _ (closed_span _) (fun x hx => (hb x hx).trans (by decide)) 3 hn,
         local_orthogonal _ (closed_span _) (orthogonal_codes _ ho)⟩

theorem orth_real (x : ℕ) (hx : x < 64) (a : ℕ) (ha : a = 64 ∨ a = 128 ∨ a = 192) :
    form (vec x) (vec a) = 0 := by
  have h6 := Nat.testBit_lt_two_pow (show x < 2^6 from hx)
  have h7 := Nat.testBit_lt_two_pow (show x < 2^7 by omega)
  rw [ox_eq]
  rcases ha with rfl | rfl | rfl <;> simp only [ox,h6,h7] <;> simp [bit,Nat.testBit_succ]

theorem linked_orthogonal (a : ℕ) (ha : a = 64 ∨ a = 128 ∨ a = 192)
    (s : Codes) (hs : ∀ x ∈ s, x < 64) (ho : pairwiseZero s = true) :
    ∀ v ∈ imageSet (adjoin a s), ∀ w ∈ imageSet (adjoin a s), form v w = 0 := by
  have hn : s.contains a = false := by
    simp only [Bool.eq_false_iff]
    intro hm
    have := hs a (List.contains_iff_mem.mp hm)
    omega
  have hl (v : V) (hv : v ∈ imageSet s) : form v (vec a) = 0 := by
    obtain ⟨_,hb,rfl⟩ := hv
    exact orth_real _ (hs _ hb) _ ha
  have hr (v : V) (hv : v ∈ imageSet s) := alternating.eq_iff.mp (hl v hv)
  intro u hu v hv
  rw [image_adjoin a s _ hn] at hu hv
  rcases hu with hu | ⟨u',hu',rfl⟩ <;> rcases hv with hv | ⟨v',hv',rfl⟩
  · exact orthogonal_codes _ ho _ hu _ hv
  · rw [map_add,orthogonal_codes _ ho _ hu _ hv', hl _ hu,add_zero]
  · rw [map_add,LinearMap.add_apply,orthogonal_codes _ ho _ hu' _ hv,hr _ hv,add_zero]
  · rw [map_add form,LinearMap.add_apply,map_add,map_add,orthogonal_codes _ ho _ hu' _ hv',
        hl _ hu',hr _ hv',alternating (vec a),add_zero,add_zero]

theorem profile_good (i : Fin 112) (s : Codes) (hs : s ∈ profile i.val) :
    (∀ x ∈ s, x < 256) ∧ s.eraseDups.length = 16 := by
  have h := List.all_eq_true.mp profile_test _ (List.mem_map.mpr ⟨i.val,
    List.mem_range.mpr i.isLt,rfl⟩)
  simp only [goodProfile,goodSpace,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨(h.2 _ hs).1.1.2, eq_of_beq (h.2 _ hs).2⟩

theorem profile_space (i : Fin 112) (s : Codes) (hs : s ∈ profile i.val) :
    closed s ∧ finrank F (localSpace s) = 4 ∧ localSpace s ≤ form.orthogonal (localSpace s) := by
  obtain ⟨hb,hn⟩ := profile_good _ _ hs
  simp only [profile,List.mem_flatMap,List.mem_map] at hs
  obtain ⟨a,ha,y,⟨d,hd,rfl⟩,rfl⟩ := hs
  have hr : a = 64 ∨ a = 128 ∨ a = 192 := by
    simp at ha
    omega
  have hc := closed_adjoin a (dyadic (i.val / 56) (i.val / 8 % 7 + 1)
    (2*(i.val / 2 % 4)+1) d) (closed_span _)
  have hh := dyadic_bounds ⟨i.val/2,by omega⟩ d hd
  simp only [Nat.div_div_eq_div_mul] at hh
  exact ⟨hc, dimension _ hc hb 4 hn,
    local_orthogonal _ hc (linked_orthogonal a hr _ hh.1 hh.2.2)⟩

end TwistCompatibility.Elliptic.Boundary
