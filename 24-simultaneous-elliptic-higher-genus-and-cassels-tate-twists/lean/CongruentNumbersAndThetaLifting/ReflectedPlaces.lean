module
public import CongruentNumbersAndThetaLifting.MixedAngles
public import CongruentNumbersAndThetaLifting.TwistTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- With the largest root at zero both nonzero roots are negative.
At the real place the signs of the two coordinates agree. -/
def reflectedClasses (t u d : ℕ) : List ℕ :=
  let L := angleSpan (2^(t+1)*u*d) (2*d) [12,28]
  if L.length = 8 then
    [0,4,9,13,32,36,41,45].filter fun x => L.contains x
  else []

def reflectedTest (u : ℕ) : Bool :=
  reflectedClasses 1 u (if u=1 ∨ u=7 then 3 else 1) == [0] &&
  reflectedClasses 2 u 1 == [0] &&
  reflectedClasses 3 u 1 == [0,36] &&
  reflectedClasses 3 u 3 == [0,9] &&
  reflectedClasses 3 u 5 == [0,45]

theorem reflected_seeds : [1,3,5,7].all reflectedTest = true := by decide +kernel

theorem full_small_spaces : oldSizes 1 = [4,4,4] ∧ oldSizes 2 = [4,4,4] := by
  decide +kernel

theorem prime_old_spaces :
    [73,5,7,11,13,17,19,23].map oldSizes =
      [[4,4,4],[2,1,2],[2,1,1],[1,2,1],[2,2,4],[4,2,2],[1,1,2],[2,2,2]] := by
  decide +kernel

/-- For a unit times a power of two, the Hilbert symbol against three
has exponent equal to the sum of the sign bit and the valuation bit. -/
def threeSymbol (code : ℕ) := (code%2 + code/4)%2

theorem tangent_at_two :
    2^2+3^2=13 ∧ 4^2+6^2=52 ∧ 6^2+4^2=52 ∧ 6^2=23+13 ∧
    (1069^2+23)%4096=0 ∧ 1069%8=5 ∧ residueBit 3 13 = 0 ∧
    threeSymbol (dyadic (3*1069-1) ^^^ differenceCode 48 52) = 1 := by
  decide +kernel

theorem right_inverse_sides {n x y : ℚ} (hn : 0 < n) (e : OnCubic n 0 x y)
    (hy : y ≠ 0) :
    let T := fromPoint (by simpa using hn : |(0:ℚ)| < n) e hy
    T.a = |(x^2-n^2)/y| ∧ T.b = |2*n*x/y| ∧ T.c = |x^2+n^2| / |y| := by
  simp [fromPoint,side_identity e hy,abs_div]

open WeierstrassCurve.Affine

theorem away_from_two {t d : ℚ} (hd : |d| < t) :
    Nonempty (Triangle t d) ↔ ∃ P : (curve t d).Point, (2:ℕ) • P ≠ 0 := by
  rw [exists_iff_affine hd]
  constructor
  · rintro ⟨x,y,h,hy⟩
    have he : y ≠ (curve t d).negY x y := by
      simp [curve,WeierstrassCurve.Affine.negY]
      intro h'; apply hy; linarith
    refine ⟨Point.some x y (regular h hy),?_⟩
    rw [two_smul,Point.add_self_of_Y_ne he]
    exact Point.some_ne_zero _
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact (hP (by rw [two_smul]; rfl)).elim
    | some x y h =>
      refine ⟨x,y,affine_eq.mp h.1,?_⟩
      rintro rfl
      exact hP (by rw [two_smul,y_zero_double])

#print axioms reflected_seeds
#print axioms full_small_spaces
#print axioms prime_old_spaces
#print axioms tangent_at_two
#print axioms right_inverse_sides
#print axioms away_from_two

end CongruentNumbersAndThetaLifting
