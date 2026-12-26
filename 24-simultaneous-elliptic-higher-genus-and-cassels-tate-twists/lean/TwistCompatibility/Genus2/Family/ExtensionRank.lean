import TwistCompatibility.Genus2.Local.StarUnit
import TwistCompatibility.Genus2.Curves.Extension

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension

open Module Submodule

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

def pair (ω : 𝕂) (v : 𝔹 × 𝔹) : 𝕂 :=
  let f := ZMod.castHom (dvd_refl 2) 𝕂
  f v.1 + ω * f v.2

open TwistCompatibility.Genus2.Local.Star (binary_cases)

theorem pair_injective {ω : 𝕂} (hw : ω^2 = 1 + ω) : Function.Injective (pair ω) := by
  have h0 : ω ≠ 0 := by intro h; simp [h] at hw
  have h1 : ω ≠ 1 := by intro h; simp [h] at hw
  rintro ⟨a,b⟩ ⟨c,d⟩
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases b with rfl | rfl <;>
    rcases binary_cases c with rfl | rfl <;> rcases binary_cases d with rfl | rfl <;>
    simp [pair, CharTwo.add_eq_zero, h0,h1, Ne.symm h0, Ne.symm h1, eq_comm (a := (0:𝕂))]

theorem four_cases {ω : 𝕂} (hw : ω^2 = 1 + ω) (z : 𝕂) :
    z = 0 ∨ z = 1 ∨ z = ω ∨ z = 1 + ω := by
  have h : Function.Bijective (pair ω) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨pair_injective hw,?_⟩
    rw [Nat.card_prod,GaloisField.card _ _ (by decide), Nat.card_eq_fintype_card, ZMod.card]
    decide
  obtain ⟨⟨a,b⟩,rfl⟩ := h.2 z
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases b with rfl | rfl <;> simp [pair]

def decode (ω : 𝕂) (n : ℕ) : (Fin (2*n) → 𝔹) →ₗ[𝔹] (Fin n → 𝕂) where
  toFun := toField ω
  map_add' := by
    intro x y
    ext i
    simp [toField]
    ring
  map_smul' := by
    intro r x
    rcases binary_cases r with rfl | rfl <;> ext i <;> simp [toField]

theorem decode_injective {ω : 𝕂} (hw : ω^2 = 1 + ω) (n : ℕ) :
    Function.Injective (decode ω n) := by
  intro x y h
  have hp (i : Fin n) :
      (x (first i),x (second i)) = (y (first i),y (second i)) :=
    pair_injective hw (congrFun h i)
  funext i
  by_cases hi : i.val < n
  · exact congrArg Prod.fst (hp ⟨i.val,hi⟩)
  · let j : Fin n := ⟨i.val - n,by omega⟩
    have he : i = second j := by apply Fin.ext; simp [second,j]; omega
    rw [he]
    exact congrArg Prod.snd (hp j)

theorem image_span {ω : 𝕂} (hw : ω^2 = 1 + ω) {n : ℕ} {l : List ℕ}
    (hb : ∀ x ∈ l, x < 2^(2*n)) :
    (rowSpace (2*n) (l ++ l.map (timesOmega n))).map (decode ω n) =
      (span 𝕂 (Set.range (extensionMatrix ω n l).row)).restrictScalars 𝔹 := by
  let m := extensionMatrix ω n l
  let r := rowSpace (2*n) (l ++ l.map (timesOmega n))
  let s := span 𝕂 (Set.range m.row)
  have he (i : Fin l.length) : decode ω n (bits (2*n) (l.get i)) = m.row i := rfl
  have hω (i : Fin l.length) : decode ω n (bits (2*n) (timesOmega n (l.get i))) = ω • m.row i :=
    omega_decode ω hw _ (hb _ (List.get_mem l i))
  apply le_antisymm
  · rw [map_le_iff_le_comap,rowSpace_le]
    intro x hx
    change decode ω n (bits (2*n) x) ∈ s
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      rw [he]
      exact subset_span (Set.mem_range_self _)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
      rw [hω]
      exact s.smul_mem _ (subset_span (Set.mem_range_self _))
  · intro x hx
    change x ∈ s at hx
    obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun 𝕂).mp hx
    apply Submodule.sum_mem
    intro i _
    have h1 : m.row i ∈ r.map (decode ω n) :=
      ⟨_,row_mem (List.mem_append_left _ (List.get_mem l i)),he i⟩
    have h2 : ω • m.row i ∈ r.map (decode ω n) :=
      ⟨_,row_mem (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem l i))),hω i⟩
    rcases four_cases hw (c i) with h|h|h|h
    · rw [h,zero_smul]
      exact Submodule.zero_mem _
    · rw [h,one_smul]
      exact h1
    · rw [h]
      exact h2
    · rw [h,add_smul,one_smul]
      exact Submodule.add_mem _ h1 h2

theorem omega_bound {n x : ℕ} (hx : x < 2^(2*n)) : timesOmega n x < 2^(2*n) := by
  have hp : 0 < 2^n := by positivity
  have hb : x >>> n < 2^n := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul hp,←pow_add,←two_mul]
    exact hx
  have hc := Nat.xor_lt_two_pow (Nat.mod_lt x hp) hb
  rw [timesOmega,Nat.shiftLeft_eq,two_mul,pow_add]
  exact (Nat.add_lt_add_right hb _).trans_le (by rw [Nat.add_comm,←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc)

theorem rank_exact {ω : 𝕂} (hw : ω^2 = 1 + ω) {n : ℕ} {l : List ℕ}
    (hb : ∀ x ∈ l, x < 2^(2*n)) :
    rankFour n l = 2 * (extensionMatrix ω n l).rank := by
  have ht : ∀ x ∈ l ++ l.map (timesOmega n), x < 2^(2*n) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hb x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact omega_bound (hb y hy)
  rw [rankFour, rank_span _ _ ht, (equivMapOfInjective _ (decode_injective hw n) _).finrank_eq,
    image_span hw hb, Matrix.rank_eq_finrank_span_row]
  let s := span 𝕂 (Set.range (extensionMatrix ω n l).row)
  have h := Module.finrank_mul_finrank 𝔹 𝕂 s
  rw [GaloisField.finrank 2 (by decide)] at h
  exact h.symm

end TwistCompatibility.Genus2.Curves.Extension
