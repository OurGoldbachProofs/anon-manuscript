import TwistCompatibility.Genus2.Family.ExtensionPencils
import TwistCompatibility.Genus2.Family.ExtensionRank
import TwistCompatibility.Genus2.Family.Equation
import TwistCompatibility.Genus2.Family.PencilBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

def digit (ω : 𝕂) (z : ℕ) :=
  (if z.testBit 0 then 1 else 0) + (if z.testBit 1 then ω else 0)

theorem parameters {ω : 𝕂} (hw : ω^2 = 1+ω) :
    Function.Bijective (fun z : Fin 4 => digit ω z.val) := by
  have hs : Function.Surjective (fun z : Fin 4 => digit ω z.val) := by
    intro a
    rcases four_cases hw a with h|h|h|h
    · exact ⟨0,by change 0+0 = a; simpa using h.symm⟩
    · exact ⟨1,by change 1+0 = a; simpa using h.symm⟩
    · exact ⟨2,by change 0+ω = a; simpa using h.symm⟩
    · exact ⟨3,h.symm⟩
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  exact ⟨hs,by rw [GaloisField.card _ _ (by decide),Nat.card_fin]; decide⟩

theorem square_digit {ω : 𝕂} (hw : ω^2 = 1+ω) (z : Fin 4) :
    digit ω (square z.val) = (digit ω z.val)^2 := by
  fin_cases z
  · change 0+0 = (0+0 : 𝕂)^2
    simp
  · change 1+0 = (1+0 : 𝕂)^2
    simp
  · change 1+ω = (0+ω)^2
    simp [hw]
  · change 0+ω = (1+ω)^2
    rw [zero_add,add_sq,one_pow,hw,←(one_add_one_eq_two : (1:𝕂) + 1 = 2),CharTwo.add_self_eq_zero]
    simp [←add_assoc,CharTwo.add_self_eq_zero]

theorem line_digit (ω : 𝕂) (z : Fin 4) :
    digit ω (1 ^^^ z.val) = 1 + digit ω z.val := by
  fin_cases z
  · change 1+0 = 1 + (0+0 : 𝕂)
    simp
  · change 0+0 = 1 + (1+0 : 𝕂)
    simp [CharTwo.add_self_eq_zero]
  · change 1+ω = 1 + (0+ω)
    simp
  · change 0+ω = 1 + (1+ω)
    simp [←add_assoc,CharTwo.add_self_eq_zero]

def vector (ω : 𝕂) (n x : ℕ) := toField ω (bits (2*n) x)

theorem vector_xor (ω : 𝕂) (n x y : ℕ) :
    vector ω n (x ^^^ y) = vector ω n x + vector ω n y := by
  unfold vector
  rw [bits_xor]
  exact map_add (decode ω n) _ _

theorem vector_scale {ω : 𝕂} (hw : ω^2 = 1+ω) {n x : ℕ} (hx : x < 2^(2*n)) (z : ℕ) :
    vector ω n (scale n z x) = digit ω z • vector ω n x := by
  have hz : vector ω n 0 = 0 := by ext; simp [vector,toField,bits]
  have ht : vector ω n (timesOmega n x) = ω • vector ω n x := omega_decode ω hw _ hx
  rw [scale,vector_xor,digit]
  cases z.testBit 0 <;> cases z.testBit 1 <;> simp [ht,hz,add_smul]

theorem vector_base {n x : ℕ} (ω : 𝕂) (hx : x < 2^n) (i : Fin n) :
    vector ω n x i = ZMod.castHom (dvd_refl 2) 𝕂 (bits n x i) := by
  have hzero : bits (2*n) x (second i) = 0 := by
    simp [bits,second,Nat.testBit_lt_two_pow
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n i.val)))]
  simp [vector,toField,hzero,show bits (2*n) x (first i) = bits n x i from rfl]

def width (ps : List ℕ) := 4*(ps.length+2)

theorem project_bound (ps : List ℕ) (p x : ℕ) : project ps p x < 2^(width ps) := by
  have h (s : List ℤ) :
      s.foldr (fun a z => restrictScalar (dual p x) (scalar p a) + 16*z) 0 < 2^(4*s.length) := by
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.foldr_cons,List.length_cons,Nat.mul_succ,pow_add]
      have ht := Pullback.restriction_bounded (dual p x) (scalar p a)
      omega
  exact (show project ps p x < _ from h (Pullback.sources ps)).trans_le
    (by rw [Pullback.length_eq,width])

theorem wide (ps : List ℕ) (p x : ℕ) : project ps p x < 2^(2*(4*(ps.length+2))) :=
  (project_bound ps p x).trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem graph_evaluation {ω : 𝕂} (hw : ω^2 = 1+ω)
    (ps : List ℕ) (p : ℕ) (A N : List ℕ) (z : Fin 4) :
    (fullBlock ps p A N z.val).map (vector ω (width ps)) =
      (Pencil.variableRows ps p A N).map (fun t =>
        let f := vector ω (width ps)
        let a := digit ω z.val
        f t.a + a • f t.b + a^2 • f t.c) := by
  rw [fullBlock,List.map_map]
  apply List.map_congr_left
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp only [Function.comp_def,vector_xor,vector_scale hw (wide ps p _),square_digit hw,width]
  rfl

theorem pair_evaluation {ω : 𝕂} (hw : ω^2 = 1+ω)
    (ps : List ℕ) (b : Plane) (z : Fin 4) :
    (pairBlock ps b z.val).map (vector ω (width ps)) =
      let f := fun x => vector ω (width ps) (project ps b.p x)
      let a := digit ω z.val
      [f b.k,f b.l,(1+a) • f b.x + a • f b.v,(1+a) • f b.y + a • f b.u] := by
  simp only [pairBlock,List.map_cons,List.map_nil,vector_xor,
    vector_scale hw (wide ps b.p _),line_digit,width]
  rfl

theorem plane_ends {t : List Chart} {b : Plane} (h : planeCheck t b = true) :
    rowSpace 8 [b.k,b.l,b.x,b.y] = rowSpace 8 (localRows t b.p 0) ∧
    rowSpace 8 [b.k,b.l,b.u,b.v] = rowSpace 8 (localRows t b.p 1) ∧
    (matrix 8 [b.k,b.l,b.x,b.y,b.u,b.v]).rank = 6 := by
  simp only [planeCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,hr⟩,_⟩,_⟩,_⟩,_⟩ := h
  refine ⟨Pencil.matching h₁,Pencil.matching h₂,?_⟩
  simp only [Pencil.matchSpace,Bool.and_eq_true,bounded_spec,List.forall_mem_append,
    List.forall_mem_cons] at h₁ h₂
  rw [←rank_eq]
  · exact hr
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  grind

end TwistCompatibility.Genus2.Curves.Extension
