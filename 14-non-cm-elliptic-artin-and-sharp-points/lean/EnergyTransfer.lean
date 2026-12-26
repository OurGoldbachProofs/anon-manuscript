import EnergyBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace EnergyTransfer
open EnergyData EnergyBounds Real Finset

theorem doubling (a b : ℝ) (ha : 27 < a) (hb : b < 4) (h : a ≤ b) : False := by
  linarith

-- The fourth and second spherical components are positive kernels.
theorem spherical (n d t : ℝ)
    (hfour : t - (3/5)*d + (3/80)*n ≥ 0)
    (htwo : d ≥ n/6) : n/12 ≤ 4*t-d := by
  linarith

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

theorem scaleTriangle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let F := fun x y z : ℝ => ((y+z-x)^2/(4*y*z))*(4*((y+z-x)^2/(4*y*z))-1)
    4*(a*b*c)^2*(a^5*F a b c + b^5*F b c a + c^5*F c a b) =
      a^7*(b+c-a)^2*((b+c-a)^2-b*c) +
      b^7*(c+a-b)^2*((c+a-b)^2-c*a) +
      c^7*(a+b-c)^2*((a+b-c)^2-a*b) := by
  dsimp
  field_simp

theorem triangleOrder (a b c p q r u v : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hr : r ≤ 0) (hu : 1 ≤ u) (hv : u ≤ v)
    (h : a^5*p+b^5*q+c^5*r ≤ 0) :
    a^5*p+u*b^5*q+v*c^5*r ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ u by linarith)
  have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ a^5*p by positivity)
  have h3 := mul_le_mul_of_nonpos_right hv (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ c^5 by positivity) hr)
  linarith only [h1,h2,h3]

theorem pad (p q : Pol) (x : ℝ) (n : ℕ) :
    ev x (List.replicate n 0 ++ addP p q) = x^n*(ev x p + ev x q) := by
  induction n with
  | zero => simp [add]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,ev,ih,Int.cast_zero,zero_add,pow_succ']
    ring

-- Lift a polynomial lower enclosure through the exponential factor.
theorem correction (x f l h a b u v : ℝ)
    (hx : 0 < x) (hl : 0 ≤ l) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 < b)
    (hu : u ≤ exp x) (hv : exp x ≤ v)
    (hpoly : 0 ≤ x^10*b^2*f + (2*a*b*l*x^5)*u - (a^2*l + b^2*h*x^10)*v) :
    h ≤ exp (-x)*f + l*(2*(a/(b*x^5))-(a/(b*x^5))^2) := by
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*a*b*l*x^5 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ a^2*l + b^2*h*x^10 by positivity)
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
    (ht : 15101/1000 < k*(3/4+Q-P+U+V-72*(l+r))) :
    15101/1000 < e := by
  rw [hm]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hp,hu,hv]) hk.le)

noncomputable def normConstant (w : Pol) (s : ℤ) : ℝ :=
  ev 0 (series s 0 w) / (479001600 * 10^26)

theorem atZero (u : Pol) : ev 0 u = (oddGain u : ℝ) := by
  cases u <;> simp [oddGain,ev]

theorem liftTarget (w : Pol) (l r h j : ℤ) (ok : target w l r h j = true) :
    (15101:ℝ)/1000 < π^4/6 * (3/4 + normConstant w (-1) - normConstant w 1 +
      2*h/10^26 + 2*j/10^26 - 72*(l/10^26 + r/10^26)) := by
  let q := oddGain (series (-1) 0 w) - oddGain (series 1 0 w)
  have exactVal : (15101*6*10^44*4*479001600*10^26 : ℤ) <
      1000*314159265358^4*(3*479001600*10^26+4*q + 4*479001600*(2*(h+j)-72*(l+r))) :=
    of_decide_eq_true ok
  have lift : (15101*6*10^44*4*479001600*10^26 : ℝ) <
      1000*314159265358^4*(3*479001600*10^26+4*q + 4*479001600*(2*((h:ℝ)+j)-72*(l+r))) := by
    exact_mod_cast exactVal
  let g : ℝ := 3/4 + normConstant w (-1) - normConstant w 1 +
      2*h/10^26 + 2*j/10^26 - 72*(l/10^26 + r/10^26)
  have t : (15101:ℝ)/1000 < (314159265358/10^11)^4/6*g := by
    unfold g normConstant
    rw [atZero,atZero]
    unfold q at lift
    rw [Int.cast_sub] at lift
    linarith only [lift]
  have hπ : (314159265358:ℝ)/10^11 < π := by linarith only [Real.pi_gt_d20]
  have gp : 0 < g := by linarith only [t]
  exact t.trans_le (by change _ ≤ π^4/6*g; gcongr)

-- The three analytic inputs are the Mellin identity, Poisson identity
-- and the two summed residual inequalities with the shell costs.
def Inputs (e : ℝ) (w : Pol) (l r h j : ℤ) : Prop :=
  ∃ p q A B : ℝ, e=π^4/6*(3/4+A+B) ∧
     normConstant w 1+p=normConstant w (-1)+q ∧
     2*h/10^26 - 72*(l/10^26) ≤ A-p ∧
     2*j/10^26 - 72*(r/10^26) ≤ B+q

theorem fromData (e : ℝ) (w : Pol) (l r h j : ℤ)
    (ok : target w l r h j = true) (hi : Inputs e w l r h j) :
    (15101:ℝ)/1000 < e := by
  obtain ⟨p,q,A,B,hm,hp,hu,hv⟩ := hi
  exact assemble p q e A B _ _ _ _ _ _ _ (by positivity) hm hp hu hv (liftTarget w l r h j ok)

theorem minimum (S : Set ℝ) (hne : S.Nonempty)
    (h : ∀ e ∈ S, Inputs e w0 0 0 306802537053596311093248 0 ∨
      Inputs e w1 0 0 0 320772130854364250112000 ∨
      Inputs e w2 39698287458815769051136 12197517645844150484992 0 0) :
    (15045646:ℝ)/1000000 < sInf S := by
  apply lt_of_lt_of_le (show (15045646:ℝ)/1000000 < 15101/1000 by norm_num)
  apply le_csInf hne
  intro e he
  rcases h e he with ha|hb|hc
  · exact (fromData e _ _ _ _ _ value0 ha).le
  · exact (fromData e _ _ _ _ _ value1 hb).le
  · exact (fromData e _ _ _ _ _ value2 hc).le

end EnergyTransfer

#print axioms EnergyTransfer.doubling
#print axioms EnergyTransfer.spherical
#print axioms EnergyTransfer.grouping
#print axioms EnergyTransfer.shortShell
#print axioms EnergyTransfer.scaleTriangle
#print axioms EnergyTransfer.triangleOrder
#print axioms EnergyTransfer.pad
#print axioms EnergyTransfer.correction
#print axioms EnergyTransfer.summed
#print axioms EnergyTransfer.assemble
#print axioms EnergyTransfer.atZero
#print axioms EnergyTransfer.liftTarget
#print axioms EnergyTransfer.fromData
#print axioms EnergyTransfer.minimum
