import GeneralizedFermatOrderThree.LossEnvelopes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- Homogeneous rows in the order of increasing size. H is normalized to 1.
L is the first log size. u,v,w are log masses at good primes of order one.
a,b,c are the portions of the three log sizes coming from order three. -/
def feasible (L u v w a b c : ℚ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
  u+a ≤ L ∧ v+b ≤ 1 ∧ w+c ≤ 1 ∧ L ≤ 1 ∧
  gx*L ≤ 1/12 + (gx+1/6)*u + 3/8*(v+w) + (gx-gc)*a + (b+c)/24 ∧
  gx ≤ 1/12 + (gx+1/6)*v + 3/8*(u+w) + (gx-gc)*b + (a+c)/24 ∧
  gx ≤ 1/12 + (gx+1/6)*w + 3/8*(u+v) + (gx-gc)*c + (a+b)/24 ∧
  db+dc ≤ 1/6 + 10/39*u + (db+1561/10000)*v + (dc+5/26)*w +
    221/10000*b + 91/10000*c ∧
  db+dc ≤ 1/6 + 10/39*u + (db+1561/10000)*w + (dc+5/26)*v +
    221/10000*c + 91/10000*b

theorem highFace :
    feasible (1/2) (7187/112500) 0 0 0 0 0 ∧
    (112500/7187 * (7187/112500) : ℚ) = 1 := by
  norm_num [feasible, gx, gc, db, dc]

theorem mixedFace :
    feasible (1/2) 0 (25129/2033919) (25129/2033919) (1/2) 0 0 ∧
    (2033919/50258 * (25129/2033919+25129/2033919) : ℚ) = 1 := by
  norm_num [feasible, gx, gc, db, dc]

theorem twoCubesFace :
    feasible (2/5) 0 0 0 0 1 1 ∧
    (1162675/10000000 * (2/5) : ℚ) < 1/12 := by
  norm_num [feasible, gx, gc, db, dc]

theorem integerHeightSlope (H R t : ℚ)
    (x : (11572/100000-1/12)*H < 172/100*t+(11572/100000+1/6)*R)
    (ht : 0 < t) : H < 54*t + 21179/2429*R := by
  linarith

theorem smallHighSlope (H R t : ℚ)
    (d : (14510/100000+5377/100000-1/6)*H < 121/100*t+10/39*R)
    (hr : 0 ≤ R) (ht : 0 < t) : H < 54*t + 21179/2429*R := by
  linarith

theorem countingMargins :
    (21179/2429/17+(21179/2429-1)/16 : ℚ) < 996/1000 ∧
    (2*(21179/2429)/18 : ℚ) < 97/100 ∧
    (15015/5986/5+(15015/5986-1)/4 : ℚ) < 88/100 ∧
    (2*(5005/2329)/5 : ℚ) < 86/100 ∧
    ((3003/997-1)/4 : ℚ) < 51/100 := by decide +kernel

#print axioms highFace
#print axioms mixedFace
#print axioms twoCubesFace
#print axioms integerHeightSlope
#print axioms smallHighSlope
#print axioms countingMargins

end GeneralizedFermatOrderThree
