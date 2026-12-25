import TwistCompatibility.Elliptic.Boundary.Coordinates
import TwistCompatibility.Elliptic.Boundary.AllTests

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

def read₂ (z : ℕ) : Pair := ![bit (z.testBit 0), bit (z.testBit 1)]

theorem read_inj {x y : ℕ} (hx : x < 4) (hy : y < 4) (h : read₂ x = read₂ y) :
    x = y := by
  have ht : ∀ i j : Fin 4, read₂ i.val = read₂ j.val → i.val = j.val := by decide +kernel
  exact ht ⟨x,hx⟩ ⟨y,hy⟩ h

theorem read_zero : read₂ 0 = 0 := by decide +kernel

theorem read_xor (x y : ℕ) : read₂ (x ^^^ y) = read₂ x + read₂ y := by
  ext i
  fin_cases i <;> simp only [read₂,Nat.testBit_xor,bit_xor,Pi.add_apply] <;> rfl

theorem read_shift (x : ℕ) : read₂ (x >>> 6) = colH x := by
  simp only [read₂,Nat.testBit_shiftRight,colH,vec]
  rfl

theorem read_mask (x y : ℕ) :
    read₂ ((x &&& 1) ||| (y &&& 2)) = ![bit (x.testBit 0),bit (y.testBit 1)] := by
  simp only [read₂,Nat.testBit_or,Nat.testBit_and,
    show (1 : ℕ).testBit 0 = true by decide, show (1 : ℕ).testBit 1 = false by decide,
    show (2 : ℕ).testBit 0 = false by decide, show (2 : ℕ).testBit 1 = true by decide]
  simp

theorem read_smul (a x : ℕ) (ha : a ∈ [0,1]) :
    read₂ (a*x) = (a : F) • read₂ x := by
  simp at ha
  rcases ha with rfl | rfl <;> simp [read_zero]

theorem read_e (x : ℕ) : read₂ (e x) = colE x := by
  rw [e,read_xor,read_mask,read_shift,Nat.testBit_shiftRight]
  ext i
  fin_cases i <;> rfl

theorem read_f (x a b : ℕ) (ha : a ∈ [0,1]) (hb : b ∈ [0,1]) :
    read₂ (f x a b) = colF x + (a : F) • colH x + (b : F) • colC x := by
  simp only [f,read_xor,read_e,read_smul a _ ha,read_smul b _ hb,read_shift,read_mask,
    Nat.testBit_shiftRight]
  have h : ![bit (x.testBit (1+0)),bit (x.testBit (3+1))] + colE x + colH x = colF x := by
    ext i
    fin_cases i <;> simp [colF,colE,colH,vec] <;> grind
  rw [h]
  rfl

theorem e_small (x : ℕ) (hx : x < 256) : e x < 4 := by
  apply Nat.xor_lt_two_pow (n := 2)
  · exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (by decide)) (Nat.and_lt_two_pow _ (by decide))
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem f_small (x a b : ℕ) (hx : x < 256) (ha : a ∈ [0,1]) (hb : b ∈ [0,1]) :
    f x a b < 4 := by
  have h6 : x >>> 6 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hg {u v : ℕ} (h : u ∈ [0,1]) (g : v < 4) : u*v < 4 := by
    simp at h
    rcases h with rfl | rfl <;> simp [g]
  have h2 (x y : ℕ) : ((x &&& 1) ||| (y &&& 2)) < 2^2 :=
    Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (by decide)) (Nat.and_lt_two_pow _ (by decide))
  exact Nat.xor_lt_two_pow (n := 2)
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h2 _ _) (e_small _ hx)) h6)
      (hg ha h6)) (hg hb (h2 _ _))

theorem colE_xor (x y : ℕ) : colE (x ^^^ y) = colE x + colE y := by
  ext i
  fin_cases i <;> simp [colE,vec_xor] <;> abel

theorem colF_xor (x y : ℕ) : colF (x ^^^ y) = colF x + colF y := by
  ext i
  fin_cases i <;> simp [colF,vec_xor] <;> abel

theorem colH_xor (x y : ℕ) : colH (x ^^^ y) = colH x + colH y := by
  ext i
  fin_cases i <;> simp [colH,vec_xor]

theorem colC_xor (x y : ℕ) : colC (x ^^^ y) = colC x + colC y := by
  ext i
  fin_cases i <;> simp [colC,vec_xor]

end TwistCompatibility.Elliptic.Boundary
