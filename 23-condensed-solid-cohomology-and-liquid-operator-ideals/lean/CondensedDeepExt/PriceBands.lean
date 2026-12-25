import CondensedDeepExt.PriceRows

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

def scale : ℝ := 1000002/1000000

def Tested (B : Band) (l h d : ℝ) : Prop :=
  l*(B.density+1/10000)+50*d ≤ curve l ∧
  h*(B.density+1/10000)+50*d ≤ curve h ∧
  B.density+1/10000 ≤ 19/10 ∧
  scale^3*B.density^2 ≤ (B.density+1/10000)^2 ∧
  B.portion ≤ l*B.density^2 ∧
  1-gainRate*B.portion*B.tail^2 < 1-d

def fees0 : Band := by
  refine ⟨17949/10000,17719/100000,75375/1000000,987472/1000000,3362/100000,10417/100000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate, discount]

lemma check0 : Tested fees0 (55/1000) (90/1000) (39/1000000) := by
  unfold Tested
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [curve, fees0,gainRate,scale]

def fees1 : Band := by
  refine ⟨17614/10000,27922/100000,77292/1000000,980111/1000000,2617/100000,8816/100000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate, discount]

lemma check1 : Tested fees1 (90/1000) (111/1000) (39/1000000) := by
  unfold Tested
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [curve, fees1,gainRate,scale]

def fees2 : Band := by
  refine ⟨17432/10000,33730/100000,78370/1000000,975871/1000000,2236/100000,7939/100000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate, discount]

lemma check2 : Tested fees2 (111/1000) (125/1000) (28/1000000) := by
  unfold Tested
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [curve, fees2,gainRate,scale]

def fees3 : Band := by
  refine ⟨17283/10000,37337/100000,79272/1000000,973219/1000000,1903/100000,7128/100000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate, discount]

lemma check3 : Tested fees3 (125/1000) (135/1000) (24/1000000) := by
  unfold Tested
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [curve, fees3,gainRate,scale]

def fees4 : Band := by
  refine ⟨17191/10000,39896/100000,79838/1000000,971329/1000000,1712/100000,6643/100000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate, discount]

lemma check4 : Tested fees4 (135/1000) (141/1000) (22/1000000) := by
  unfold Tested
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [curve, fees4,gainRate,scale]


lemma curve_chord {w l h m d : ℝ}
    (hl : l ≤ w) (hu : w ≤ h) (hh : h ≤ 141/1000) (hlt : l < h)
    (ha : l*m+50*d ≤ curve l) (hb : h*m+50*d ≤ curve h) :
    w*m+50*d ≤ curve w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  have hsign := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (show 0 ≤ 2-l-h-w by linarith only [hl,hu,hh])
  unfold curve at *
  linarith only [mul_nonneg (sub_nonneg.mpr hlt.le) hsign,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]

def Offer (x y h : ℝ) (k : ℕ) (B : Band) (d : ℝ) : Prop :=
  let w := (↑(15*k):ℝ)*h
  w ≤ 141/1000 ∧ 1-d ≤ x ∧ 1-gainRate*B.portion*B.tail^2 < y ∧
    B.density+1/10000 ≤ 19/10 ∧ scale^3*B.density^2 ≤ (B.density+1/10000)^2 ∧
    B.portion ≤ w*B.density^2 ∧ w*(B.density+1/10000)+50*d ≤ curve w

lemma Tested.offer {x y a l h d : ℝ} {B : Band} {k : ℕ}
    (hb : Tested B l h d) (hlt : l < h) (hh : h ≤ 141/1000)
    (hl : l ≤ (↑(15*k):ℝ)*a) (hu : (↑(15*k):ℝ)*a ≤ h)
    (hx : 1-d ≤ x) (hy : 1-d ≤ y) : Offer x y a k B d :=
  ⟨hu.trans hh,hx,hb.2.2.2.2.2.trans_le hy,hb.2.2.1,hb.2.2.2.1,
    hb.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)),
    curve_chord hl hu hh hlt hb.1 hb.2.1⟩

lemma select_offer {x y : ℝ} (hp : 0 < P) (hu : 0 < U) (hs : U ≤ 94/10000*P^2)
    (hx : 1-39/1000000+222/1000*(U/P^2)^2 ≤ x)
    (hy : 1-39/1000000+222/1000*(U/P^2)^2 ≤ y) :
    ∃ k B d, Offer x y (U/P^2) k B d := by
  rcases le_or_gt U (74/10000*P^2) with h|h
  · obtain ⟨k,ha,hb⟩ := count_choices hp hu h
    rw [← le_div_iff₀ (sq_pos_of_pos hp),mul_div_assoc] at ha
    rw [← div_le_iff₀ (sq_pos_of_pos hp),mul_div_assoc] at hb
    have hx' : 1-39/1000000 ≤ x := by linarith only [hx,sq_nonneg (U/P^2)]
    have hy' : 1-39/1000000 ≤ y := by linarith only [hy,sq_nonneg (U/P^2)]
    rcases le_total ((↑(15*k):ℝ)*(U/P^2)) (90/1000) with hk|hk
    · exact ⟨k,_,_,check0.offer (by norm_num) (by norm_num) ha hk hx' hy'⟩
    exact ⟨k,_,_,check1.offer (by norm_num) (by norm_num) hk hb hx' hy'⟩
  have hmin : 111/1000 ≤ 15*(U/P^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [h]
  have hmax : 15*(U/P^2) ≤ 141/1000 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [hs]
  rcases le_total (15*(U/P^2)) (125/1000) with hk|hk
  · have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111/1000) hmin 2
    refine ⟨1,_,_,check2.offer (by norm_num) (by norm_num) ?_ ?_ ?_ ?_⟩
    · simpa only [Nat.mul_one,Nat.cast_ofNat] using hmin
    · simpa only [Nat.mul_one,Nat.cast_ofNat] using hk
    · linarith only [hl,hx]
    · linarith only [hl,hy]
  rcases le_total (15*(U/P^2)) (135/1000) with he|he
  · have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 125/1000) hk 2
    refine ⟨1,_,_,check3.offer (by norm_num) (by norm_num) ?_ ?_ ?_ ?_⟩
    · simpa only [Nat.mul_one,Nat.cast_ofNat] using hk
    · simpa only [Nat.mul_one,Nat.cast_ofNat] using he
    · linarith only [hl,hx]
    · linarith only [hl,hy]
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 135/1000) he 2
  refine ⟨1,_,_,check4.offer (by norm_num) (by norm_num) ?_ ?_ ?_ ?_⟩
  · simpa only [Nat.mul_one,Nat.cast_ofNat] using he
  · simpa only [Nat.mul_one,Nat.cast_ofNat] using hmax
  · linarith only [hl,hx]
  · linarith only [hl,hy]

end CondensedDeepExt.Price
