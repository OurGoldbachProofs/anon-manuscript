import TwistCompatibility.Genus2.Family.ExtensionWeil
import TwistCompatibility.Genus2.Family.ExtensionRank
import Mathlib.Tactic.FinCases

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension.Weil

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

def slot (i j : Fin 4) : Fin 10 :=
  ![![0,1,2,3],![1,4,5,6],![2,5,7,8],![3,6,8,9]] i j

def upper (M : Matrix (Fin 4) (Fin 4) 𝔹) : Fin 10 → 𝔹 :=
  ![M 0 0,M 0 1,M 0 2,M 0 3,M 1 1,M 1 2,M 1 3,M 2 2,M 2 3,M 3 3]

def decodeMatrix (z : Fin 1024) : Matrix (Fin 4) (Fin 4) 𝔹 :=
  Matrix.of fun i j => bits 10 z.val (slot i j)

theorem as_rows (z : Fin 1024) :
    matrix 4 (background z.val) = decodeMatrix z := by
  have hr (a b : Fin 4) :
      ((background z.val).get a).testBit b.val = z.val.testBit (slot a b).val := by
    fin_cases a <;> fin_cases b <;>
      simp +ground [List.get_eq_getElem, background, -Nat.testBit_zero, -Nat.and_one_is_mod,
        Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,slot] <;> rfl
  ext i j
  exact congrArg (fun b : Bool => if b then (1:𝔹) else 0) (hr i j)

theorem ten_bits : Function.Bijective (fun z : Fin 1024 => bits 10 z.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 10
    · have he := congrFun h ⟨i,hi⟩
      simp only [bits] at he
      split at he <;> split at he <;> simp_all
    · have hp : 2^10 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hp)]
  · rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin]
    decide

theorem recover_upper (z : Fin 1024) :
    upper (decodeMatrix z) = bits 10 z.val := by
  funext i
  fin_cases i <;> rfl

/-- Each symmetric background occurs at exactly one of the 1,024 addresses. -/
theorem all_symmetric (M : Matrix (Fin 4) (Fin 4) 𝔹) :
    M.IsSymm ↔ ∃! z : Fin 1024, matrix 4 (background z.val) = M := by
  simp only [as_rows]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := ten_bits.2 (upper M)
    change bits 10 z.val = upper M at hz
    refine ⟨z,?_,?_⟩
    · ext i j
      change bits 10 z.val (slot i j) = M i j
      rw [hz]
      fin_cases i <;> fin_cases j <;> first | rfl | exact h.apply _ _
    · intro y hy
      apply ten_bits.1
      change bits 10 y.val = bits 10 z.val
      rw [hz,←recover_upper,hy]
  · rintro ⟨z,rfl,_⟩
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

theorem zip_bound {l r : List ℕ} {n : ℕ}
    (hl : ∀ x ∈ l, x < 16) (hr : ∀ x ∈ r, x < 16)
    (f : ℕ → ℕ → ℕ) (hf : ∀ a b, a < 16 → b < 16 → f a b < n) :
    ∀ x ∈ l.zipWith f r, x < n := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    cases r with
    | nil => simp
    | cons b r =>
      simp only [List.zipWith_cons_cons,List.forall_mem_cons] at *
      exact ⟨hf a b hl.1 hr.1,ih hl.2 hr.2⟩

theorem row_bounds {d m : List ℕ} (hd : d ∈ deltas) (hm : m ∈ allBackgrounds) :
    (∀ x ∈ m, x < 2^4) ∧ (∀ x ∈ atOne d m, x < 2^4) ∧ (∀ x ∈ atOmega d m, x < 2^(2*4)) := by
  have h := bounded_spec.mp (List.all_eq_true.mp words_ok.2.1 m hm)
  have t := bounded_spec.mp (List.all_eq_true.mp words_ok.2.2 d hd)
  simp only [List.forall_mem_append] at t
  have hx (a b : ℕ) (ha : a < 16) (hb : b < 16) : a ^^^ b < 2^4 :=
    Nat.xor_lt_two_pow ha hb
  refine ⟨h,zip_bound h t.1 _ hx,zip_bound (zip_bound h t.2 _ hx) t.1 _ ?_⟩
  intro a b ha hb
  rw [Nat.shiftLeft_eq]
  omega

def exactCounts (ω : 𝕂) (d : List ℕ) : ℕ × ℕ :=
  let both := allBackgrounds.filter fun m =>
    (matrix 4 m).rank < 4 && (matrix 4 (atOne d m)).rank < 4
  (both.length,both.countP fun m => (extensionMatrix ω 4 (atOmega d m)).rank == 4)

theorem counts_exact {ω : 𝕂} (hw : ω^2 = 1+ω) {d : List ℕ} (hd : d ∈ deltas) :
    exactCounts ω d = counts d := by
  have hf : (allBackgrounds.filter fun m =>
      (matrix 4 m).rank < 4 && (matrix 4 (atOne d m)).rank < 4) =
      allBackgrounds.filter (singular d) := by
    apply List.filter_congr
    intro m hm
    obtain ⟨h1,h2,_⟩ := row_bounds hd hm
    rw [singular,←rank_eq 4 _ h1,←rank_eq 4 _ h2]
  unfold exactCounts counts
  rw [hf]
  apply congrArg (Prod.mk _)
  apply List.countP_congr
  intro m hm
  have hb := (row_bounds hd (List.mem_filter.mp hm).1).2.2
  rw [rank_exact hw hb,beq_iff_eq,beq_iff_eq]
  omega

theorem escape_counts {ω : 𝕂} (hw : ω^2 = 1+ω) :
    deltas.map (exactCounts ω) = [(320,320),(320,160),(320,160),(320,160)] := by
  rw [List.map_congr_left (g := counts) (fun _ hd => counts_exact hw hd)]
  simp only [deltas,List.map_cons,List.map_nil,identity_count,alternating_count,
    one_pair_count,two_pair_count]

end TwistCompatibility.Genus2.Curves.Extension.Weil
