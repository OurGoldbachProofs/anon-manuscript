import TwistCompatibility.Genus2.Minors.Descent

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap

namespace Refinement

abbrev E (n : ℕ) := Sites (fun _ : Unit => n)
abbrev F := ZMod 2
abbrev U (n : ℕ) := (E n → F) × (E n → F)

/-- A single nonzero diagonal entry violates the common quadratic condition. -/
def background (n : ℕ) : Matrix (E n) (E n) F :=
  diagonal fun x => if x.2.val = 0 then 1 else 0

def W (n : ℕ) := presented (1 : Matrix (E n) (E n) F) (background n)

def s (n : ℕ) (I : Finset Unit) :=
  finrank F (W n ⊓ axes (extract F (fun _ : Unit => n) I) : Submodule F (U n))

theorem selfDual (n : ℕ) : SelfDual (W n) :=
  selfDual_presented (by intro x y e; simpa using e) (by ext i j; by_cases h : i = j <;> simp [background,h,Ne.symm])

theorem mem (n : ℕ) (x y : E n → F) : (x,y) ∈ W n ↔ background n *ᵥ x + y = 0 := by
  change (∃ u, (1 : Matrix (E n) (E n) F) *ᵥ u = x ∧
    background n *ᵥ u + (1 : Matrix (E n) (E n) F)ᵀ *ᵥ y = 0) ↔ _
  simp

theorem horizontal (n : ℕ) : s n ∅ = nullity (background n) := by
  let f := (LinearMap.inl F (E n → F) (E n → F))
  have h : (ker (background n).mulVecLin).map f =
      W n ⊓ axes (extract F (fun _ : Unit => n) ∅) := by
    ext ⟨x,y⟩
    let : IsEmpty (Rows (fun _ : Unit => n) ∅) :=
      ⟨fun u => Finset.notMem_empty _ u.property⟩
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,0) = (x,y) from he)
      exact ⟨(mem n _ _).mpr (by rw [add_zero];exact hu),Subsingleton.elim _ _,
        ⟨0,map_zero _⟩⟩
    · rintro ⟨hxy,_,z,hz⟩
      change (extract F (fun _ : Unit => n) ∅)ᵀ *ᵥ z = y at hz
      have hy : y = 0 := by rw [← hz,show z = 0 from Subsingleton.elim _ _,mulVec_zero]
      clear hz
      subst y
      exact ⟨x,by simpa using (mem n _ _).mp hxy,rfl⟩
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have hh := restrictedRank f (ker (background n).mulVecLin)
  rw [h,ker_eq_bot.mpr hf,inf_bot_eq,finrank_bot,add_zero] at hh
  exact hh

theorem vertical (n : ℕ) : s n {()} = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply bot_unique
  rintro ⟨x,y⟩ ⟨hxy,hx,_⟩
  have he : x = 0 := by
    ext i
    exact (extract_at {()} x ⟨i,Finset.mem_singleton.mpr (Subsingleton.elim _ _)⟩).symm.trans
      (congrFun (show extract F (fun _ : Unit => n) {()} *ᵥ x = 0 from hx) _)
  subst x
  have hy : y = 0 := by simpa using (mem n _ _).mp hxy
  exact Prod.ext rfl hy

theorem horizontal_value (n : ℕ) (hn : n ≠ 0) : s n ∅ + 1 = n := by
  have hr : (background n).rank = 1 := by
    rw [background,Matrix.rank_diagonal,Fintype.card_eq_one_iff]
    refine ⟨⟨⟨(),⟨0,Nat.pos_of_ne_zero hn⟩⟩,by simp⟩,?_⟩
    rintro ⟨⟨⟨⟩,⟨j,hj⟩⟩,h⟩
    simp at h
    subst j
    rfl
  rw [horizontal,add_comm,← hr,rank_nullity]
  simp [E,Sites,Fintype.card_sigma]

/-- One rank-one site. The minimum is zero but one is unattainable. -/
theorem rank_one : SelfDual (W 1) ∧ ∀ I, s 1 I = 0 := by
  refine ⟨selfDual 1,fun I => ?_⟩
  have ht := horizontal_value 1 (by decide)
  rcases (show ∀ J : Finset Unit, J = ∅ ∨ J = {()} by decide) I with rfl|rfl
  · omega
  · exact vertical 1

/-- One rank-two site. The minimum is zero yet one is attainable. -/
theorem rank_two : SelfDual (W 2) ∧ s 2 {()} = 0 ∧ s 2 ∅ = 1 := by
  have ht := horizontal_value 2 (by decide)
  exact ⟨selfDual 2,vertical 2,by omega⟩

end Refinement

end TwistCompatibility.Genus2.Minors
