import TwistCompatibility.Elliptic.Instances.ModelCheck
import TwistCompatibility.Elliptic.Boundary.Assembly
import TwistCompatibility.Elliptic.Instances.UnitColumns

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module Submodule
open Boundary (V vec bit form ox ox_eq imageSet localSpace profile profile_space profile_length)
open TwistCompatibility.Genus2.Curves (bits)

theorem all_models : models.map Model.curve = examples ++ [starA,starB,pairA,pairB] := rfl

theorem matching {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels) :
    m.index < 112 ∧ m.shift < 8 ∧ modelCodes m l ∈ profile m.index ∧
    imageSet (actualCodes m.curve l) = imageSet (modelCodes m l) ∧
    boundaryRows m.curve l = (boundaryGenerators m.curve l).map (rowProj (src m.curve)) := by
  have h := List.all_eq_true.mp model_check m hm
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hc := h.2 l hl
  simp only [matchAt,sameCodes,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq] at hc
  refine ⟨h.1.1,h.1.2,?_,?_,hc.2⟩
  · have ht : l ^^^ m.shift < (profile m.index).length := by
      have he : (profile m.index).length = 8 := profile_length ⟨_,h.1.1⟩
      rw [he]
      exact Nat.xor_lt_two_pow (n := 3) (List.mem_range.mp hl) h.1.2
    rw [modelCodes,List.getElem?_eq_getElem ht,Option.getD_some]
    exact List.getElem_mem _
  · ext v
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨a,hc.1.1 _ ha,he⟩
    · rintro ⟨a,ha,he⟩
      exact ⟨a,hc.1.2 _ ha,he⟩

theorem matched_space {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels) :
    localSpace (actualCodes m.curve l) = localSpace (modelCodes m l) ∧
    finrank F (localSpace (modelCodes m l)) = 4 ∧
    form.orthogonal (localSpace (modelCodes m l)) = localSpace (modelCodes m l) := by
  obtain ⟨hi,_,hs,hc,_⟩ := matching hm hl
  obtain ⟨_,hn,ho⟩ := profile_space ⟨_,hi⟩ _ hs
  refine ⟨congrArg (span F) hc,hn,(Submodule.eq_of_le_of_finrank_eq ho ?_).symm⟩
  rw [LinearMap.BilinForm.finrank_orthogonal Boundary.nonsingular,finrank_pi,
    Fintype.card_fin,hn]

theorem digit_bits (x y : Bool) (i : ℕ) (hi : i < 2) :
    Nat.testBit (x.toNat + 2*y.toNat) i = if i = 0 then x else y := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl <;> cases x <;> cases y <;> decide

theorem projected_bit (xs : List ℤ) (w j i : ℕ) (hj : j < xs.length) (hi : i < 2) :
    (rowProj xs w).testBit (2*j+i) = ox w (columnCode xs[j] i) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    have hd : (ox w (columnCode a 0)).toNat + 2*(ox w (columnCode a 1)).toNat < 2^2 := by
      cases ox w (columnCode a 0) <;> cases ox w (columnCode a 1) <;> decide
    rw [rowProj,List.foldr_cons,add_comm,Nat.testBit_two_pow_mul_add _ hd]
    cases j with
    | zero =>
      rw [mul_zero,zero_add,ite_eq_left hi,digit_bits _ _ i hi,List.getElem_cons_zero]
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl|rfl <;> rfl
    | succ j =>
      rw [ite_eq_right (by omega),show 2*(j+1)+i-2=2*j+i by omega,List.getElem_cons_succ]
      exact ih _ (by simpa using hj)

def colAt (c : Curve) (i : Fin (dim c)) : V :=
  vec (columnCode ((src c)[i.val/2]?.getD 0) (i.val%2))

theorem proj_coeff (c : Curve) (w : ℕ) (i : Fin (dim c)) :
    bits (dim c) (rowProj (src c) w) i = form (vec w) (colAt c i) := by
  have h : i.val/2 < (src c).length := by
    have hi := i.isLt
    simp [src]
    unfold dim at hi
    omega
  rw [colAt,List.getElem?_eq_getElem h,Option.getD_some,ox_eq,
    ← projected_bit _ _ _ _ h (Nat.mod_lt i.val (by decide)),Nat.div_add_mod]
  rfl

def localization (c : Curve) : (Fin (dim c) → F) →ₗ[F] V where
  toFun v := ∑ i, v i • colAt c i
  map_add' v v' := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum,smul_smul]

theorem proj_apply (c : Curve) (w : ℕ) (v : Fin (dim c) → F) :
    bits (dim c) (rowProj (src c) w) ⬝ᵥ v = form (vec w) (localization c v) := by
  simp only [dotProduct,proj_coeff,localization,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
    map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  exact fun _ _ => mul_comm _ _

theorem linear_tests (s : List ℕ) (u : V) :
    (∀ w ∈ s, form (vec w) u = 0) ↔
      u ∈ form.orthogonal (localSpace (s.foldr Boundary.adjoin [0])) := by
  have step (t : List ℕ) :
      (∀ v ∈ imageSet (t.foldr Boundary.adjoin [0]), form v u = 0) ↔
      ∀ w ∈ t, form (vec w) u = 0 := by
    induction t with
    | nil => simp [imageSet,Boundary.vec_zero]
    | cons x xs ih =>
      let t := xs.foldr Boundary.adjoin [0]
      have ht : 0 ∈ imageSet t := (Boundary.closed_span xs).1
      rw [List.foldr_cons,List.forall_mem_cons,← ih]
      by_cases hx : t.contains x = false
      · constructor
        · intro hall
          refine ⟨hall _ ((Boundary.image_adjoin x t _ hx).mpr (Or.inr ⟨_,ht,zero_add _⟩)),?_⟩
          exact fun v hv => hall _ ((Boundary.image_adjoin x t _ hx).mpr (Or.inl hv))
        · rintro ⟨hx',ht'⟩ v hv
          rcases (Boundary.image_adjoin x t _ hx).mp hv with hv|⟨y,hy,rfl⟩
          · exact ht' _ hv
          · rw [map_add,LinearMap.add_apply,hx',ht' _ hy,zero_add]
      · have hm : t.contains x = true := by cases he : t.contains x <;> simp_all
        change (∀ v ∈ imageSet (Boundary.adjoin x t), form v u = 0) ↔ _
        rw [Boundary.adjoin,ite_eq_left hm]
        exact ⟨fun h => ⟨h _ ⟨x,List.contains_iff_mem.mp hm,rfl⟩,h⟩,fun h => h.2⟩
  rw [← step]
  have he := Boundary.localSpace_eq _ (Boundary.closed_span s)
  rw [← he]
  rfl

/-- The combined dyadic and real equations are exactly the pullback
of the normalized Lagrangian, after the stated label change. -/
theorem boundary_iff {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels)
    (v : Fin (dim m.curve) → F) :
    (∀ x ∈ boundaryRows m.curve l, bits (dim m.curve) x ⬝ᵥ v = 0) ↔
      localization m.curve v ∈ localSpace (modelCodes m l) := by
  obtain ⟨he,_,ho⟩ := matched_space hm hl
  rw [(matching hm hl).2.2.2.2,List.forall_mem_map]
  simp only [proj_apply]
  rw [linear_tests]
  rw [← ho,← he]
  rfl

theorem solutions_iff {m : Model} (hm : m ∈ models) {l : ℕ} (hl : l ∈ labels)
    (z : ℕ) (v : Fin (dim m.curve) → F) :
    v ∈ solutions m.curve l z ↔ localization m.curve v ∈ localSpace (modelCodes m l) ∧
      ∀ x ∈ oddRows m.curve z, bits (dim m.curve) x ⬝ᵥ v = 0 := by
  rw [solutions,rows_zero,rows,List.forall_mem_append,boundary_iff hm hl]

end TwistCompatibility.Elliptic.Descent
