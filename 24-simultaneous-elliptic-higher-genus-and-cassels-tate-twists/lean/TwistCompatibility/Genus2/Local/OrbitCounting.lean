import TwistCompatibility.Genus2.Local.OrbitPartition

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

abbrev MatFour := Matrix (Fin 4) (Fin 4) 𝕂

def liftMatrix : Mat →+* MatFour := (ZMod.castHom (dvd_refl 2) 𝕂).mapMatrix

/-- With M = JN the pencil is A + zJ + z²M. -/
def deform (z : 𝕂) (M A : Mat) : MatFour :=
  liftMatrix A + z • liftMatrix J + z^2 • liftMatrix M

def singularEnds (M A : Mat) : Bool := A.rank < 4 && (A + (M + J)).rank < 4

def escape (z : 𝕂) (M A : Mat) : Bool := (deform z M A).rank == 4

def tally (z : 𝕂) (M : Mat) : ℕ × ℕ :=
  let both := space.filter (singularEnds M)
  (both.length,both.countP (escape z M))

/-- The counts are cardinalities of sets of matrices. -/
theorem tally_card (z : 𝕂) (M : Mat) :
    tally z M =
      ({A : Mat | A.IsSymm ∧ A.rank < 4 ∧ (A + (M + J)).rank < 4}.ncard,
       {A : Mat | A.IsSymm ∧ (deform z M A).rank = 4 ∧
          A.rank < 4 ∧ (A + (M + J)).rank < 4}.ncard) := by
  simp only [tally,←List.countP_eq_length_filter,List.countP_filter,count_as_card,
    escape,singularEnds,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem zero_value (M A : Mat) : deform 0 M A = liftMatrix A := by simp [deform]

theorem one_value (M A : Mat) : deform 1 M A = liftMatrix (A + (M + J)) := by
  simp [deform]
  ac_rfl

theorem omega_value {ω : 𝕂} (hw : ω^2 = 1 + ω) (M A : Mat) :
    deform ω M A = liftMatrix (A+M) + ω • liftMatrix (M+J) := by
  simp only [deform,map_add,hw,add_smul,one_smul,smul_add]
  ac_rfl

theorem lift_pull (P A : Mat) :
    liftMatrix (pull P A) = pull (liftMatrix P) (liftMatrix A) := by
  rw [pull,map_mul,map_mul]
  rfl

theorem pull_add {K : Type} [Semiring K] (P A B : Matrix (Fin 4) (Fin 4) K) :
    pull P (A+B) = pull P A + pull P B := by rw [pull,mul_add,add_mul]; rfl

theorem pull_scale (z : 𝕂) (P A : MatFour) : pull P (z • A) = z • pull P A := by
  rw [pull,Matrix.mul_smul,Matrix.smul_mul]
  rfl

variable {P M L : Mat}

theorem Sp.deform_rank (h : Sp P) (z : 𝕂) (M A : Mat) :
    (deform z (pull P M) (pull P A)).rank = (deform z M A).rank := by
  obtain ⟨Q,_,_,hp⟩ := h.inverse
  have he : liftMatrix P * liftMatrix Q = 1 := by rw [←map_mul,hp,map_one]
  rw [←pull_rank he (deform z M A)]
  simp only [deform,pull_add,pull_scale,←lift_pull,show pull P J = J from h]

theorem Sp.singular (h : Sp P) (M A : Mat) :
    singularEnds (pull P M) (pull P A) = singularEnds M A := by
  simp only [singularEnds,←h.shift,←pull_add,h.rank]

theorem Sp.reindex (h : Sp P) : (space.map (pull P)).Perm space := by
  rw [List.perm_ext_iff_of_nodup (space_nodup.map h.injective) space_nodup]
  intro A
  simp only [List.mem_map,mem_space]
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact pull_symm P hB
  · intro hA
    obtain ⟨Q,hQ,hp,_⟩ := h.inverse
    exact ⟨pull Q A,pull_symm Q hA,by rw [←pull_mul,hp,pull_one]⟩

/-- Simultaneous change of basis gives a bijection of the 1,024 backgrounds
preserving both endpoint ranks and the rank at any extension parameter. -/
theorem Congruent.tally_eq (h : Congruent M L) (z : 𝕂) : tally z M = tally z L := by
  obtain ⟨P,hP,rfl⟩ := h
  have hc (f : Mat → Mat → Bool) (he : ∀ A, f (pull P M) (pull P A) = f M A) :
      space.countP (f M) = space.countP (f (pull P M)) := by
    rw [←hP.reindex.countP_eq (f (pull P M)),List.countP_map]
    exact List.countP_congr fun A _ => by rw [Function.comp_apply,he]
  simp only [tally,←List.countP_eq_length_filter,List.countP_filter]
  have fe (A : Mat) :
      (escape z (pull P M) (pull P A) && singularEnds (pull P M) (pull P A)) =
      (escape z M A && singularEnds M A) := by
    rw [escape,escape,hP.deform_rank,hP.singular]
  exact congrArg₂ Prod.mk (hc singularEnds (hP.singular M))
    (hc (fun B A => escape z B A && singularEnds B A) fe)


end TwistCompatibility.Genus2.Local.Orbit
