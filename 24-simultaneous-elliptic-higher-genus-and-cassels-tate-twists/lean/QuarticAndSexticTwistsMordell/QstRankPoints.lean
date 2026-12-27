module

public import QuarticAndSexticTwistsMordell.QstRankObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

noncomputable def rankP : (sCurve 113).Point :=
  Point.some 2 11 (sNonsingular (by decide) (by norm_num))

noncomputable def rankQ : (sCurve 113).Point :=
  Point.some (-4) 7 (sNonsingular (by decide) (by norm_num))

noncomputable def rankR : (sCurve 113).Point :=
  Point.some 8 25 (sNonsingular (by decide) (by norm_num))

theorem rankPQ : rankP + rankQ = Point.some (22/9) (-305/27)
    (sNonsingular (k := 113) (by decide) (by norm_num)) := by
  have hx : (2 : ℚ) ≠ -4 := by norm_num
  rw [rankP, rankQ, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx]
  norm_num [addY, negY, sCurve]

theorem rankPR : rankP + rankR = Point.some (-41/9) (116/27)
    (sNonsingular (k := 113) (by decide) (by norm_num)) := by
  have hx : (2 : ℚ) ≠ 8 := by norm_num
  rw [rankP, rankR, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx]
  norm_num [addY, negY, sCurve]

theorem rankQR : rankQ + rankR = Point.some (-7/4) (-83/8)
    (sNonsingular (k := 113) (by decide) (by norm_num)) := by
  have hx : (-4 : ℚ) ≠ 8 := by norm_num
  rw [rankQ, rankR, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx]
  norm_num [addY, negY, sCurve]

theorem rankPQR : rankP + rankQ + rankR = Point.some (806/25) (-22921/125)
    (sNonsingular (k := 113) (by decide) (by norm_num)) := by
  have hx : (22/9 : ℚ) ≠ 8 := by norm_num
  rw [rankPQ, rankR, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx]
  norm_num [addY, negY, sCurve]

theorem rankNotP (T : (sCurve 113).Point) : T + T ≠ rankP :=
  rankNoHalf 7 (by decide) 2 1 (by norm_num) (by decide +kernel) T

theorem rankNotQ (T : (sCurve 113).Point) : T + T ≠ rankQ :=
  rankNoHalf 7 (by decide) (-4) 1 (by norm_num) (by decide +kernel) T

theorem rankNotR (T : (sCurve 113).Point) : T + T ≠ rankR :=
  rankNoHalf 7 (by decide) 8 1 (by norm_num) (by decide +kernel) T

theorem rankNotPQ (T : (sCurve 113).Point) : T + T ≠ rankP + rankQ := by
  rw [rankPQ]
  exact rankNoHalf 7 (by decide) 22 9 (by norm_num) (by decide +kernel) T

theorem rankNotPR (T : (sCurve 113).Point) : T + T ≠ rankP + rankR := by
  rw [rankPR]
  exact rankNoHalf 7 (by decide) (-41) 9 (by norm_num) (by decide +kernel) T

theorem rankNotQR (T : (sCurve 113).Point) : T + T ≠ rankQ + rankR := by
  rw [rankQR]
  exact rankNoHalf 11 (by decide) (-7) 4 (by norm_num) (by decide +kernel) T

theorem rankNotPQR (T : (sCurve 113).Point) : T + T ≠ rankP + rankQ + rankR := by
  rw [rankPQR]
  exact rankNoHalf 7 (by decide) 806 25 (by norm_num) (by decide +kernel) T

end QuarticAndSexticTwistsMordell

