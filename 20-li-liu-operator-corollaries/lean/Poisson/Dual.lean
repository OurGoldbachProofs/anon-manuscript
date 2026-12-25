import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Poisson.Nest
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι]

def value (A : ι → ι → ℝ) (x y : ι → ℝ) := ∑ i, ∑ j, A i j * x i * y j
def cost (p x : ι → ℝ) := ∑ i, p i * x i ^ 2

/-- After absorbing v into the rows and columns, p_i = |v_i|².
The two-vector inequality is the contraction test in this normalization. -/
structure Feasible (s p : ι → ℝ) (A : ι → ι → ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  zero : ∀ i j, s i + s j ≤ 1 → A i j = 0
  contract : ∀ x y, 2 * value A x y ≤ cost p x + cost p y

def Prices (s a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ i j, 1 < s i + s j → 1 ≤ a i * a j

private def box (a c : ℝ) := (Ioc (0:ℝ) a).indicator (fun _ => c)

private theorem intBox (a c : ℝ) : Integrable (box a c) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (by simp [Real.volume_Ioc])

private theorem boxValue (a c : ℝ) (ha : 0 ≤ a) :
    (∫ t : ℝ, box a c t) = a * c := by
  rw [box, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
      sub_zero, max_eq_left ha, smul_eq_mul]

/-- Factor the edge kernel through characteristic functions of two intervals. -/
theorem upper {s p a : ι → ℝ} {A : ι → ι → ℝ}
    (h : Feasible s p A) (ha : Prices s a) :
    value A 1 1 ≤ ∑ i, p i * a i := by
  let X := fun (t : ℝ) i => box (a i)⁻¹ (a i) t
  let Y := fun (t : ℝ) i => box (a i) 1 t
  have L (i j : ι) (t : ℝ) :
      A i j * X t i * Y t j = box (a i)⁻¹ (A i j * a i) t := by
    by_cases e : s i + s j ≤ 1
    · simp [h.zero i j e, box, Set.indicator]
    have he := ha.2 i j (not_le.mp e)
    have hp : 0 < a i := lt_of_le_of_ne (ha.1 i) (by
      intro h0
      rw [← h0, zero_mul] at he
      norm_num at he)
    have ht : (a i)⁻¹ ≤ a j := (inv_le_iff_one_le_mul₀ hp).2 (by rw [mul_comm]; exact he)
    by_cases b : t ∈ Ioc (0:ℝ) (a i)⁻¹
    · have b' : t ∈ Ioc (0:ℝ) (a j) := ⟨b.1,b.2.trans ht⟩
      simp [X,Y,box,b,b']
    · simp [X,box,b]
  have R (i : ι) (t : ℝ) :
      p i * X t i ^ 2 = box (a i)⁻¹ (p i * a i^2) t := by
    simp only [X,box,Set.indicator]
    split <;> simp
  have T (i : ι) (t : ℝ) :
      p i * Y t i ^ 2 = box (a i) (p i) t := by
    simp only [Y,box,Set.indicator]
    split <;> simp
  have hL (i : ι) :
      Integrable (fun t => ∑ j, box (a i)⁻¹ (A i j * a i) t) :=
    integrable_finsetSum _ fun _ _ => intBox _ _
  have hX : Integrable (fun t => ∑ i, box (a i)⁻¹ (p i * a i^2) t) :=
    integrable_finsetSum _ fun _ _ => intBox _ _
  have hY : Integrable (fun t => ∑ i, box (a i) (p i) t) :=
    integrable_finsetSum _ fun _ _ => intBox _ _
  have b := integral_mono
    ((integrable_finsetSum Finset.univ (fun i _ => hL i)).const_mul (2:ℝ))
    (hX.add hY) (fun t => by
      simpa only [value,cost,L,R,T,Pi.add_apply] using h.contract (X t) (Y t))
  simp only [Pi.add_apply] at b
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hL i),
      integral_add hX hY, integral_finsetSum _ (fun _ _ => intBox _ _),
      integral_finsetSum _ (fun _ _ => intBox _ _)] at b
  have c (i j : ι) : (a i)⁻¹ * (A i j * a i) = A i j := by
    by_cases hi : a i = 0
    · have hz : s i + s j ≤ 1 := le_of_not_gt (fun e => by
        have := ha.2 i j e
        norm_num [hi] at this)
      simp [h.zero i j hz]
    field_simp
  have e (i : ι) : (a i)⁻¹ * (p i * a i ^ 2) = p i * a i := by
    by_cases hi : a i = 0
    · simp [hi]
    field_simp
  have hnn (i : ι) := inv_nonneg.mpr (ha.1 i)
  simp only [integral_finsetSum _ (fun _ _ => intBox _ _),
    show ∀ i c, (∫ t, box (a i)⁻¹ c t) = (a i)⁻¹ * c from fun i c => boxValue _ _ (hnn i), show ∀ i c, (∫ t, box (a i) c t) = (a i) * c from fun i c => boxValue _ _ (ha.1 i), c, e, mul_comm (a _) (p _)] at b
  simp only [value, Pi.one_apply, mul_one]
  linarith only [b]

def scores (s : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {z | ∃ A, Feasible s z.1 A ∧ z.2 ≤ value A 1 1}

theorem mix {s : ι → ℝ} {u v : (ι → ℝ) × ℝ} (hu : u ∈ scores s) (hv : v ∈ scores s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a • u + b • v ∈ scores s := by
  obtain ⟨A,hA,l⟩ := hu
  obtain ⟨B,hB,r⟩ := hv
  let C := fun i j => a * A i j + b * B i j
  have val (x y : ι → ℝ) : value C x y = a * value A x y + b * value B x y := by
    simp only [value, C, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have cst (x : ι → ℝ) : cost (a • u + b • v).1 x = a * cost u.1 x + b * cost v.1 x := by
    simp only [cost, Prod.fst_add, Prod.smul_fst, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨C, ⟨?_,?_,?_⟩, ?_⟩
  · intro i j
    simp only [C,hA.symm i j,hB.symm i j]
  · intro i j h
    simp [C,hA.zero i j h,hB.zero i j h]
  · intro x y
    rw [val,cst,cst]
    linarith only [mul_le_mul_of_nonneg_left (hA.contract x y) ha,
      mul_le_mul_of_nonneg_left (hB.contract x y) hb]
  · rw [val]
    exact add_le_add (mul_le_mul_of_nonneg_left l ha) (mul_le_mul_of_nonneg_left r hb)

theorem trivialScore {s q : ι → ℝ} (h : ∀ i, 0 ≤ q i) : (q,0) ∈ scores s := by
  refine ⟨0, ⟨fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩, by simp [value]⟩
  intro x y
  have nn (z : ι → ℝ) : 0 ≤ cost q z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
  simpa [value] using add_nonneg (nn x) (nn y)

def better (p : ι → ℝ) (R : ℝ) : Set ((ι → ℝ) × ℝ) :=
  {z | (∀ i, z.1 i < p i) ∧ R < z.2}

theorem separator (s p : ι → ℝ) (hp : ∀ i, 0 < p i) (R : ℝ)
    (bound : ∀ A, Feasible s p A → value A 1 1 ≤ R) :
    ∃ f : StrongDual ℝ ((ι → ℝ) × ℝ), 0 < -f (0,1) ∧
      f (p,R) ≤ 0 ∧ ∀ z ∈ scores s, 0 ≤ f z := by
  have op : IsOpen (better p R) := by
    have e : better p R = (⋂ i, {z : (ι → ℝ) × ℝ | z.1 i < p i}) ∩
        {z | R < z.2} := by ext; simp [better]
    rw [e]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  have cv : Convex ℝ (better p R) := by
    intro x hx y hy a b ha hb he
    have aux (u v w : ℝ) (hu : u < w) (hv : v < w) : a*u+b*v < w := by
      calc
        _ ≤ (a+b)*max u v := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
            (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
        _ < w := by rw [he, one_mul]; exact max_lt hu hv
    refine ⟨fun i => aux _ _ _ (hx.1 i) (hy.1 i), ?_⟩
    change R < a*x.2+b*y.2
    linarith only [aux _ _ _ (neg_lt_neg hx.2) (neg_lt_neg hy.2)]
  have disj : Disjoint (better p R) (scores s) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨A,hA,hzA⟩
    have c (x : ι → ℝ) : cost z.1 x ≤ cost p x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.1 i).le (sq_nonneg _)
    exact (hz.2.trans_le hzA).not_ge (bound A
      ⟨hA.symm,hA.zero,fun x y => (hA.contract x y).trans (add_le_add (c x) (c y))⟩)
  obtain ⟨f,u,left,right⟩ := geometric_hahn_banach_open cv op
    (show Convex ℝ (scores s) from fun _ h _ g _ _ a b _ => mix h g a b) disj
  have z0 : (0 : (ι → ℝ) × ℝ) ∈ scores s := trivialScore fun _ => le_rfl
  have hu : u ≤ 0 := by simpa using right _ z0
  have r0 : 0 ≤ R := by
    obtain ⟨A,h,g⟩ := trivialScore (s:=s) fun i => (hp i).le
    exact g.trans (bound A h)
  have neg : 0 < -f (0,1) := by
    have h := (left ((R+1) • ((0,1) : (ι → ℝ) × ℝ))
      ⟨fun i => by simpa using hp i, by simp⟩).trans_le hu
    rw [map_smul, smul_eq_mul] at h
    exact neg_pos.mpr (neg_of_mul_neg_right h (by positivity))
  refine ⟨f,neg,?_,?_⟩
  · let g := fun t : ℝ => f ((1-t) • p, R+t)
    have hh : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), g t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      refine (left _ ⟨fun i => ?_, by simpa using ht'⟩).le.trans hu
      change (1-t)*p i < p i
      nlinarith only [mul_pos ht' (hp i)]
    have h := le_of_tendsto (show Filter.Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (g 0))
      from (show Continuous g by unfold g; fun_prop).continuousWithinAt) hh
    simpa [g] using h
  · intro z hz
    by_contra! h
    let a := (u-1)/f z
    have ha : 0 ≤ a := div_nonneg_of_nonpos (by linarith) h.le
    have h' := right _ (mix hz z0 ha (le_refl 0))
    simp only [zero_smul,add_zero,map_smul,smul_eq_mul,a,div_mul_cancel₀ _ h.ne] at h'
    linarith

section
variable [DecidableEq ι]

def unitV (i : ι) : ι → ℝ := fun j => if i=j then 1 else 0

theorem pairScore {s : ι → ℝ} {i j : ι} (h : 1 < s i + s j) (u v : ℝ) :
    (u^2 • unitV i + v^2 • unitV j, 2*u*v) ∈ scores s := by
  let A := fun k l => u*v*(unitV i k * unitV j l + unitV j k * unitV i l)
  have e (x y : ι → ℝ) :
      value A x y = u*v*(x i*y j + x j*y i) := by
    have aux (m n : ι) :
        (∑ k, ∑ l, u*v*(unitV m k*unitV n l)*x k*y l) = u*v*x m*y n := by
      simp [unitV,ite_mul,mul_ite]
    simp only [value,A,mul_add (u*v),add_mul,Finset.sum_add_distrib,aux]
    ring
  refine ⟨A, ⟨?_,?_,?_⟩, by simp [e]; linarith⟩
  · intro k l
    dsimp [A]
    ring
  · intro k l b
    simp only [A,unitV]
    split_ifs <;> (subst_vars; linarith)
  · intro x y
    have g (z : ι → ℝ) : cost (u^2 • unitV i + v^2 • unitV j) z =
        u^2*z i^2 + v^2*z j^2 := by
      simp [cost,unitV,add_mul,ite_mul,mul_ite,Finset.sum_add_distrib]
    rw [e,g,g]
    nlinarith only [sq_nonneg (u*x i-v*y j),sq_nonneg (u*y i-v*x j)]

theorem lower (s p : ι → ℝ) (hp : ∀ i, 0 < p i) (R : ℝ)
    (bound : ∀ A, Feasible s p A → value A 1 1 ≤ R) :
    ∃ a, Prices s a ∧ ∑ i, p i * a i ≤ R := by
  obtain ⟨f,hf,hu,hg⟩ := separator s p hp R bound
  let a := fun i => f (unitV i,0) / -f (0,1)
  have nn (i : ι) : 0 ≤ a i := div_nonneg
    (hg _ (trivialScore fun j => by simp [unitV]; split <;> norm_num)) hf.le
  refine ⟨a,⟨nn,?_⟩,?_⟩
  · intro i j hij
    have pair (u v : ℝ) : 2*u*v ≤ a i*u^2+a j*v^2 := by
      have e : (u^2 • unitV i + v^2 • unitV j, 2*u*v) =
          u^2 • (unitV i, (0:ℝ)) + v^2 • (unitV j, (0:ℝ)) +
          (2*u*v) • ((0,1) : (ι → ℝ) × ℝ) := by
        ext <;> simp
      have b := hg _ (pairScore hij u v)
      rw [e,map_add,map_add,map_smul,map_smul,map_smul] at b
      simp only [smul_eq_mul] at b
      unfold a
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (le_div_iff₀ hf).mpr
      nlinarith only [b]
    have hi : 0 < a i := lt_of_le_of_ne (nn i) (by
      intro h
      have l := pair (a j + 1) 1
      rw [← h] at l
      nlinarith only [l,nn j])
    apply le_of_mul_le_mul_left _ hi
    nlinarith only [pair 1 (a i)]
  · have e : (p,R) = (∑ i, p i • (unitV i,(0:ℝ))) + R • ((0,1) : (ι → ℝ) × ℝ) := by
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,unitV,mul_ite]
    rw [e,map_add,map_sum,map_smul] at hu
    simp only [map_smul,smul_eq_mul] at hu
    simp only [a,← mul_div_assoc,← Finset.sum_div]
    exact (div_le_iff₀ hf).mpr (by linarith only [hu])
end

theorem duality (s p : ι → ℝ) (hp : ∀ i, 0 < p i) (R : ℝ) :
    (∀ A, Feasible s p A → value A 1 1 ≤ R) ↔
    ∃ a, Prices s a ∧ (∀ i j, s i ≤ s j → a i ≤ a j) ∧ ∑ i, p i * a i ≤ R := by
  classical
  constructor
  · intro h
    obtain ⟨a,ha,l⟩ := lower s p hp R h
    have sel (i : ι) : ∃ j, s i ≤ s j ∧ ∀ k, s i ≤ s k → a j ≤ a k := by
      let t := Finset.univ.filter (fun j => s i ≤ s j)
      obtain ⟨j,hj,hm⟩ := Finset.exists_min_image t a (show t.Nonempty from ⟨i,by simp [t]⟩)
      exact ⟨j, (Finset.mem_filter.mp hj).2,fun k hk => hm k (by simp [t,hk])⟩
    choose j hj hm using sel
    refine ⟨fun i => a (j i),⟨fun i => ha.1 _,?_⟩,?_,?_⟩
    · intro i k he
      exact ha.2 _ _ (he.trans_le (add_le_add (hj i) (hj k)))
    · intro i k he
      exact hm i _ (he.trans (hj k))
    · exact le_trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i i le_rfl) (hp i).le) l
  · rintro ⟨a,ha,_,h⟩ A hA
    exact (upper hA ha).trans h

#print axioms intBox
#print axioms boxValue
#print axioms upper
#print axioms mix
#print axioms trivialScore
#print axioms separator
#print axioms pairScore
#print axioms lower
#print axioms duality
end
end Poisson.Nest
