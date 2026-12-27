module

public import SymmetricTableauxAndCodingBounds.CodLinearDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Golay


open Matrix Coding Finset

abbrev Bit := ZMod 2
abbrev Index := Fin 12
abbrev Pos := Index ⊕ Index
abbrev Half := Index → Bit
abbrev Word := Pos → Bit

/-- The border has eleven ones. The inner block tests the sum of two residues
against the squares modulo eleven, including zero. -/
def brow (i j : Index) : Bit :=
  if i.val = 0 then if j.val = 0 then 0 else 1
  else if j.val = 0 then 1
  else if ((i.val + j.val) % 11) ∈ [0, 1, 3, 4, 5, 9] then 1 else 0

def B : Matrix Index Index Bit := Matrix.of brow

def G : Matrix Index Pos Bit := Matrix.fromCols 1 B

lemma binary (x : Bit) : x = 0 ∨ x = 1 := by
  revert x; decide +kernel

lemma weight_val {ι : Type} [Fintype ι] (v : ι → Bit) : hammingNorm v = ∑ i, (v i).val := by
  rw [hammingNorm, card_filter]
  apply sum_congr rfl
  intro i _
  rcases binary (v i) with e|e <;> simp [e, Bit, ZMod.val_one]

lemma gram : ∀ i j : Index, brow i ⬝ᵥ brow j = if i = j then 1 else 0 := by
  decide +kernel

lemma row_weights : ∀ i : Index, ∑ j, (brow i j).val = if i = 0 then 11 else 7 := by
  decide +kernel

lemma pair_weights : ∀ i j : Index, i ≠ j → 6 ≤ ∑ k, (brow i k + brow j k).val := by
  decide +kernel


theorem symmetric : Bᵀ = B := by
  ext i j
  change brow j i = brow i j
  exact (show ∀ a b : Index, brow b a = brow a b by decide +kernel) i j

theorem orthogonal : B * Bᵀ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact gram i j

theorem square : B * B = 1 := by simpa only [symmetric] using orthogonal

lemma swap (u : Half) : (u ᵥ* B) ᵥ* B = u := by rw [vecMul_vecMul,square,vecMul_one]

def encode : Half →ₗ[Bit] Word where
  toFun u := u ᵥ* G
  map_add' := add_vecMul G
  map_smul' := fun c u => smul_vecMul c u G

def code := LinearMap.range encode

lemma systematic (u : Half) :
    encode u = Sum.elim u (u ᵥ* B) := by
  change u ᵥ* (Matrix.fromCols 1 B) = _
  rw [vecMul_fromCols,vecMul_one]

lemma injective : Function.Injective encode := by
  intro u v he
  rw [systematic,systematic] at he
  exact funext fun i => congrFun he (.inl i)

theorem dimension : Module.finrank Bit code = 12 := by
  unfold code
  rw [← (LinearEquiv.ofInjective encode injective).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem cardinality : (words code).card = 4096 := by
  have he : words code = univ.image encode := by
    ext w
    simp [code,LinearMap.mem_range]
  rw [he,card_image_of_injective _ injective,card_univ]
  simp [Half,Index,Bit,ZMod.card]

lemma length_24 : Fintype.card Pos = 24 := by simp [Pos,Index]

lemma weight_encode (u : Half) :
    hammingNorm (encode u) = hammingNorm u + hammingNorm (u ᵥ* B) := by
  rw [systematic,weight_val,weight_val,weight_val,Fintype.sum_sum_type]
  rfl

lemma dot_encode (u : Half) (x : Word) : encode u ⬝ᵥ x =
    u ⬝ᵥ ((x ∘ Sum.inl) + ((x ∘ Sum.inr) ᵥ* B)) := by
  rw [systematic,dotProduct_add,← mulVec_transpose B (x ∘ Sum.inr), symmetric, dotProduct_mulVec]
  unfold dotProduct
  rw [Fintype.sum_sum_type]; rfl

lemma dot_code (x y : Word) (hx : x ∈ code) (hy : y ∈ code) : x ⬝ᵥ y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [dot_encode,systematic]
  change u ⬝ᵥ (v + ((v ᵥ* B) ᵥ* B)) = 0
  rw [swap,CharTwo.add_self_eq_zero,dotProduct_zero]

theorem self_dual : dual code = code := by
  refine le_antisymm ?_ (fun y hy x hx => dot_code x y hx hy)
  intro x hx
  have h : (x ∘ Sum.inl) + ((x ∘ Sum.inr) ᵥ* B) = 0 := by
    funext i
    have e := hx (encode (Pi.single i 1)) ⟨_,rfl⟩
    rw [dot_encode,single_dotProduct,one_mul] at e
    exact e
  have e := eq_neg_of_add_eq_zero_left h
  rw [CharTwo.neg_eq] at e
  refine ⟨x ∘ Sum.inl,?_⟩
  rw [systematic]
  funext i
  cases i with
  | inl j => rfl
  | inr j =>
    change ((x ∘ Sum.inl) ᵥ* B) j = x (.inr j)
    rw [e,swap]; rfl

end SymmetricTableauxAndCodingBounds.Golay
