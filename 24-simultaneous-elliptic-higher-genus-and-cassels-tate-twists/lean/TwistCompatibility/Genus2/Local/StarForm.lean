import TwistCompatibility.Genus2.Family.Branch

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

/-- The four coordinates are the existing quotient model, with the sixth bit zeroed. -/
def liftWord : V →ₗ[𝔹] Word where
  toFun := binary
  map_add' := by intros; ext i; fin_cases i <;> simp [binary]; abel
  map_smul' := by intros; ext i; fin_cases i <;> simp [binary,mul_add]

def liftEven : V →ₗ[𝔹] EvenWords := liftWord.codRestrict EvenWords even_binary

def weil : LinearMap.BilinForm 𝔹 V :=
  LinearMap.mk₂ 𝔹 (fun x y => liftWord x ⬝ᵥ liftWord y)
    (by intros; rw [map_add,add_dotProduct])
    (by intros; rw [map_smul,smul_dotProduct])
    (by intros; rw [map_add,dotProduct_add])
    (by intros; rw [map_smul,dotProduct_smul])

theorem weil_apply (x y : V) : weil x y = pairing x y := rfl

theorem weil_quotient (x y : EvenWords) : weil (cut x) (cut y) = x.val ⬝ᵥ y.val :=
  pairing_quotient x y

theorem dim_V : finrank 𝔹 V = 4 := by simp [V]

theorem weil_matrix (x y : V) : weil x y = x ⬝ᵥ y + (∑ i, x i) * (∑ j, y j) := by
  simp [weil_apply,pairing,dotProduct,binary,Fin.sum_univ_succ]
  ring

theorem weil_symm (x y : V) : weil x y = weil y x :=
  dotProduct_comm (binary x) (binary y)

theorem weil_alt : weil.IsAlt := by
  intro x
  simp [weil_matrix,dotProduct,Fin.sum_univ_succ]
  grind

theorem weil_separates {x : V} (h : ∀ y, weil x y = 0) : x = 0 := by
  have a := h ![1,0,0,0]
  have b := h ![0,1,0,0]
  have c := h ![0,0,1,0]
  have d := h ![0,0,0,1]
  simp [weil_matrix,dotProduct,Fin.sum_univ_succ] at a b c d
  ext i
  fin_cases i <;> simp <;> grind

theorem weil_nondegenerate : weil.Nondegenerate :=
  ⟨fun _ h => weil_separates h, fun _ h => weil_separates fun y => (weil_symm _ y).trans (h y)⟩

abbrev H := V × V

def oddForm (ε : 𝔹) : LinearMap.BilinForm 𝔹 H :=
  let v := LinearMap.fst 𝔹 V V
  let u := LinearMap.snd 𝔹 V V
  weil.comp v u + weil.comp u v + ε • weil.comp v v

theorem oddForm_apply (ε : 𝔹) (x y : H) :
    oddForm ε x y = weil x.1 y.2 + weil x.2 y.1 + ε * weil x.1 y.1 := rfl

theorem odd_symm (ε : 𝔹) (x y : H) : oddForm ε x y = oddForm ε y x := by
  rw [oddForm_apply,oddForm_apply,weil_symm x.1 y.2,weil_symm x.2 y.1,weil_symm x.1 y.1,add_comm (weil y.2 x.1)]

theorem odd_alt (ε : 𝔹) : (oddForm ε).IsAlt := by
  intro x
  rw [oddForm_apply,weil_symm x.1 x.2,weil_alt x.1,CharTwo.add_self_eq_zero,mul_zero,zero_add]

theorem odd_separates (ε : 𝔹) {x : H} (h : ∀ y, oddForm ε x y = 0) : x = 0 := by
  have hv : x.1 = 0 := weil_separates fun y => by simpa [oddForm_apply] using h (0,y)
  exact Prod.ext hv (weil_separates fun y => by simpa [oddForm_apply,hv] using h (y,0))

theorem odd_nondegenerate (ε : 𝔹) : (oddForm ε).Nondegenerate :=
  ⟨fun _ h => odd_separates ε h, fun _ h => odd_separates ε fun y => (odd_symm ε _ y).trans (h y)⟩

theorem lagrangian (ε : 𝔹) {L : Submodule 𝔹 H} (hd : finrank 𝔹 L = 4)
    (hi : ∀ x ∈ L, ∀ y ∈ L, oddForm ε x y = 0) : (oddForm ε).orthogonal L = L := by
  have h := dimensionPerp (odd_nondegenerate ε) L
  rw [finrank_prod,dim_V] at h
  exact (Submodule.eq_of_le_of_finrank_eq
    (fun y hy => LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => hi x hx y hy) (by omega)).symm

def updateRank (L M : Submodule 𝔹 H) := 4 - finrank 𝔹 (L ⊓ M : Submodule 𝔹 H)

/-- Consecutive leaf pairs (0,1), (2,3), (4,5) in the even-word quotient. -/
def b : Fin 3 → V := ![![1,1,0,0], ![0,0,1,1], ![1,1,1,1]]

theorem three_pairs : b 0 + b 1 + b 2 = 0 := by
  ext i
  fin_cases i <;> decide

theorem pair_orthogonal (i j : Fin 3) : weil (b i) (b j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [weil_apply,pairing,binary,dotProduct,b,Fin.sum_univ_succ]
    <;> grind

abbrev Bits := Fin 3 → 𝔹

def combine : Bits →ₗ[𝔹] V :=
  ∑ i, (LinearMap.proj i).smulRight (b i)

theorem combine_apply (x : Bits) : combine x = ∑ i, x i • b i := by
  simp [combine,LinearMap.sum_apply]

theorem combine_coordinates (x : Bits) :
    combine x = ![x 0 + x 2, x 0 + x 2, x 1 + x 2, x 1 + x 2] := by
  ext i
  fin_cases i <;> simp [combine_apply,b,Fin.sum_univ_succ]

theorem combine_kernel (x : Bits) : combine x = 0 ↔ ∀ i, x i = x 2 := by
  rw [combine_coordinates]
  constructor
  · intro h i
    have a : x 0 + x 2 = 0 := congrFun h 0
    have c : x 1 + x 2 = 0 := congrFun h 2
    fin_cases i
    · exact CharTwo.add_eq_zero.mp a
    · exact CharTwo.add_eq_zero.mp c
    · rfl
  · intro h
    ext i
    fin_cases i <;> simp [h 0,h 1,CharTwo.add_self_eq_zero]

theorem combine_pairing (x : Bits) (u : V) :
    weil (combine x) u = ∑ i, x i * weil (b i) u := by
  simp [combine_apply,map_sum,LinearMap.sum_apply]

theorem y_relation (u : V) : ∑ i, weil (b i) u = 0 := by
  rw [Fin.sum_univ_three,← LinearMap.add_apply,← map_add,← LinearMap.add_apply,← map_add,
    three_pairs,map_zero,LinearMap.zero_apply]

/-- The coefficient bits are depth parities, extended by zero off the chosen pairs. -/
def N (d : Bits) : V →ₗ[𝔹] V :=
  ∑ i, d i • (weil (b i)).smulRight (b i)

theorem N_apply (d : Bits) (x : V) :
    N d x = ∑ i, (d i * weil (b i) x) • b i := by
  simp [N,LinearMap.sum_apply,mul_smul]

theorem N_combine (d : Bits) (x : V) :
    N d x = combine (fun i => d i * weil (b i) x) := by rw [N_apply,combine_apply]

theorem N_pair (d : Bits) (i : Fin 3) : N d (b i) = 0 := by
  simp [N_apply,pair_orthogonal]

theorem N_squared (d : Bits) (x : V) : N d (N d x) = 0 := by
  rw [N_apply d x]
  simp [map_sum,N_pair]

theorem N_selfAdjoint (d : Bits) (x y : V) : weil (N d x) y = weil x (N d y) := by
  rw [N_combine,combine_pairing,weil_symm x,N_combine,combine_pairing]
  apply Finset.sum_congr rfl
  intros
  ring

def R (d : Bits) : V →ₗ[𝔹] V := LinearMap.id + N d

theorem R_apply (d : Bits) (x : V) : R d x = x + N d x := rfl

theorem R_involutive (d : Bits) : Function.Involutive (R d) := by
  intro x
  rw [R_apply,R_apply,map_add,N_squared,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem R_isometry (d : Bits) (x y : V) : weil (R d x) (R d y) = weil x y := by
  rw [R_apply,R_apply,map_add weil,LinearMap.add_apply,map_add,map_add,N_selfAdjoint,
    N_selfAdjoint,N_squared,map_zero]
  grind

end TwistCompatibility.Genus2.Local.Star
