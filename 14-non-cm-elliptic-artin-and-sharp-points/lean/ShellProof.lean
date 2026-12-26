import PositiveChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace ShellProof
open RadialCheck PositiveChart Real Finset

theorem grouping {ι : Type} (F : Finset ι) (f : ι → ℝ) (rot : ι ≃ ι)
    (hi : F.map rot.toEmbedding = F)
    (h : ∀ i ∈ F, f i + f (rot i) + f (rot (rot i)) ≤ 0) :
    ∑ i ∈ F, f i ≤ 0 := by
  have hr (g : ι → ℝ) : ∑ i ∈ F, g (rot i) = ∑ i ∈ F, g i := by
    simpa only [hi, Equiv.coe_toEmbedding] using (sum_map F rot.toEmbedding g).symm
  have u := sum_nonpos h
  rw [sum_add_distrib, sum_add_distrib, hr (fun i => f (rot i)), hr f] at u
  linarith only [u]

theorem shortShell (W V off : ℝ) (h : W^2/12 ≤ 6*V + off)
    (ht : off ≤ 0) : 2*W - V ≤ 72 := by
  nlinarith only [h,ht,sq_nonneg (W-72)]

-- Lift a polynomial lower enclosure through the exponential factor.
theorem correction (x f l h a b u v : ℝ)
    (hx : 0 < x) (hl : 0 ≤ l) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 < b)
    (hu : u ≤ exp x) (hv : exp x ≤ v)
    (hpoly : 0 ≤ x^2*b^2*f + (2*a*b*l*x)*u - (a^2*l + b^2*h*x^2)*v) :
    h ≤ exp (-x)*f + l*(2*(a/(b*x))-(a/(b*x))^2) := by
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*a*b*l*x by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ a^2*l + b^2*h*x^2 by positivity)
  rw [exp_neg]
  field_simp
  linarith only [hpoly,h1,h2]

theorem summed {ι : Type} (f w h : ι → ℝ) (F W H l : ℝ)
    (hf : HasSum f F) (hw : HasSum w W) (hh : HasSum h H)
    (hs : ∀ i, h i ≤ f i + l*w i) (hl : 0 ≤ l) (hu : W ≤ 72) :
    H - 72*l ≤ F := by
  have he := hasSum_le hs hh (hf.add (hw.mul_left l))
  linarith only [he,mul_le_mul_of_nonneg_left hu hl]

theorem assemble (p q e A B P Q U V l r k : ℝ)
    (hk : 0 < k)
    (hm : e=k*(3/4+A+B))
    (hp : P+p=Q+q)
    (hu : U-72*l ≤ A-p)
    (hv : V-72*r ≤ B+q)
    (ht : 151507/10000 < k*(3/4+Q-P+U+V-72*(l+r))) :
    151507/10000 < e := by
  rw [hm]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hp,hu,hv]) hk.le)

noncomputable def normConstant (w : Pol) (s : ℤ) : ℝ :=
  ev 0 (series s 0 w) / (479001600 * 10^26)

theorem atZero (u : Pol) : ev 0 u = (oddGain u : ℝ) := by
  cases u <;> simp [oddGain,ev]

theorem liftTarget (w : Pol) (l r h j : ℤ) (ok : target w l r h j = true) :
    (151507:ℝ)/10000 < π^4/6 * (3/4 + normConstant w (-1) - normConstant w 1 +
      2*h/10^26 + 2*j/10^26 - 72*(l/10^26 + r/10^26)) := by
  let q := oddGain (series (-1) 0 w) - oddGain (series 1 0 w)
  have exactVal : (151507*6*10^44*4*479001600*10^26 : ℤ) <
      10000*314159265358^4*(3*479001600*10^26+4*q + 4*479001600*(2*(h+j)-72*(l+r))) :=
    of_decide_eq_true ok
  have lift : (151507*6*10^44*4*479001600*10^26 : ℝ) <
      10000*314159265358^4*(3*479001600*10^26+4*q + 4*479001600*(2*((h:ℝ)+j)-72*(l+r))) := by
    exact_mod_cast exactVal
  let g : ℝ := 3/4 + normConstant w (-1) - normConstant w 1 +
      2*h/10^26 + 2*j/10^26 - 72*(l/10^26 + r/10^26)
  have t : (151507:ℝ)/10000 < (314159265358/10^11)^4/6*g := by
    unfold g normConstant
    rw [atZero,atZero]
    unfold q at lift
    rw [Int.cast_sub] at lift
    linarith only [lift]
  have hπ : (314159265358:ℝ)/10^11 < π := by linarith only [Real.pi_gt_d20]
  have gp : 0 < g := by linarith only [t]
  exact t.trans_le (by change _ ≤ π^4/6*g; gcongr)


-- One side of the Mellin expansion, the residual and the short weight.
-- All pointwise comparisons are explicit before summation.
def Side (v : ℝ) (cost fee : ℤ) : Prop :=
  ∃ (f w h : ℕ → ℝ) (W H : ℝ), HasSum f v ∧ HasSum w W ∧ HasSum h H ∧
    W ≤ 72 ∧ 2*fee/10^26 ≤ H ∧
    ∀ i, h i ≤ f i + (cost/10^26)*w i

theorem sideLower (v : ℝ) (l h : ℤ) (hl : 0 ≤ l) (hx : Side v l h) :
    2*h/10^26 - 72*(l/10^26) ≤ v := by
  obtain ⟨f,w,g,W,H,hf,hw,hg,hW,hH,hi⟩ := hx
  exact (sub_le_sub hH le_rfl).trans
    (summed f w g v W H (l/10^26) hf hw hg hi (by positivity) hW)

def Inputs (e : ℝ) (w : Pol) (l r h j : ℤ) : Prop :=
  ∃ p q A B : ℝ, e=π^4/6*(3/4+A+B) ∧
     normConstant w 1+p=normConstant w (-1)+q ∧
     Side (A-p) l h ∧ Side (B+q) r j

theorem fromData (e : ℝ) (w : Pol) (l r h j : ℤ)
    (ok : target w l r h j = true) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hi : Inputs e w l r h j) : (151507:ℝ)/10000 < e := by
  obtain ⟨p,q,A,B,hm,hp,hu,hv⟩ := hi
  exact assemble p q e A B _ _ _ _ _ _ _ (by positivity) hm hp (sideLower _ _ _ hl hu)
    (sideLower _ _ _ hr hv) (liftTarget w l r h j ok)

theorem minimum (S : Set ℝ) (hne : S.Nonempty)
    (h : ∀ e ∈ S, Inputs e w0 0 0 507463445971270182633472 0 ∨
      Inputs e w1 0 0 0 480536714908690743820288 ∨
      Inputs e w2 0 0 297633704664018959990784 201981677510198179135488 ∨
      Inputs e w3 0 33089588915601798070272 292334363160858530414592 0 ∨
      Inputs e w4 60194206617425422581760 0 0 166713544443485352886272 ∨
      Inputs e w5 56493612379207173668864 28461689668198331318272 0 0) :
    (151506:ℝ)/10000 < sInf S := by
  apply lt_of_lt_of_le (show (151506:ℝ)/10000 < 151507/10000 by norm_num)
  apply le_csInf hne
  intro e he
  rcases h e he with ha|hb|hc|hd|he'|hf
  · exact (fromData e _ _ _ _ _ value0 (by decide) (by decide) ha).le
  · exact (fromData e _ _ _ _ _ value1 (by decide) (by decide) hb).le
  · exact (fromData e _ _ _ _ _ value2 (by decide) (by decide) hc).le
  · exact (fromData e _ _ _ _ _ value3 (by decide) (by decide) hd).le
  · exact (fromData e _ _ _ _ _ value4 (by decide) (by decide) he').le
  · exact (fromData e _ _ _ _ _ value5 (by decide) (by decide) hf).le

end ShellProof

#print axioms ShellProof.grouping
#print axioms ShellProof.shortShell
#print axioms ShellProof.correction
#print axioms ShellProof.summed
#print axioms ShellProof.assemble
#print axioms ShellProof.atZero
#print axioms ShellProof.liftTarget
#print axioms ShellProof.sideLower
#print axioms ShellProof.fromData
#print axioms ShellProof.minimum
