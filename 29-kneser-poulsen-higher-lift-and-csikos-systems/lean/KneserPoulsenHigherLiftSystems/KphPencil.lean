import KneserPoulsenHigherLiftSystems.KphDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Pencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The off-diagonal squared distances are a_i+a_j. The sum of x is one. -/
def gram (a x : ι → ℝ) (h : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then a i else 0) + h - a i*x i - a j*x j

theorem action (a x : ι → ℝ) (h : ℝ) (v : ι → ℝ) (i : ι) :
    (gram a x h).mulVec v i = a i*v i + (h-a i*x i)*(∑ j, v j) - ∑ j, a j*x j*v j := by
  have eq j : gram a x h i j * v j =
      (if i=j then a i*v j else 0) + (h-a i*x i)*v j - a j*x j*v j := by
    simp only [gram,Matrix.of_apply]
    split <;> ring
  unfold Matrix.mulVec dotProduct
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  simp

theorem form (a x : ι → ℝ) (h : ℝ) (v : ι → ℝ) :
    dotProduct (star v) ((gram a x h).mulVec v) =
      (∑ i, a i*(v i - x i*(∑ j, v j))^2) + (h-∑ i, a i*x i^2)*(∑ j, v j)^2 := by
  let s := ∑ i, v i
  let u := ∑ i, a i*x i*v i
  have eq i : v i * (gram a x h).mulVec v i =
      a i*(v i-x i*s)^2 + (h*s-u)*v i + s*(a i*x i*v i) - s^2*(a i*x i^2) := by
    rw [action]
    unfold s u
    ring
  rw [star_trivial]
  unfold dotProduct
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  unfold s u
  ring

theorem psd (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, x i = 1) (h : ℝ) :
    (gram a x h).PosSemidef ↔ ∑ i, a i*x i^2 ≤ h := by
  constructor
  · intro hp
    have hn := hp.dotProduct_mulVec_nonneg x
    rw [form,hx] at hn
    simpa only [mul_one,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,Finset.sum_const_zero,one_pow,zero_add,sub_nonneg] using hn
  intro hh
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    simp only [gram,Matrix.of_apply]
    by_cases he : i = j
    · rw [he]
    simp only [ite_eq_right he,ite_eq_right (Ne.symm he)]
    ring
  intro v
  rw [form]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _))

theorem criterion (a x w : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, x i = 1) (h : ℝ)
    (hw : ∀ i, w i = a i + h - 2*a i*x i) :
    (∑ i, a i*x i^2) ≤ h ↔
      ∃ A : Matrix ι ι ℝ, A.PosSemidef ∧ (∀ i, A i i = w i) ∧
      ∀ i j, i ≠ j → w i + w j - 2 * A i j = a i + a j := by
  rw [← psd _ _ ha hx]
  constructor
  · intro hg
    refine ⟨gram a x h,hg,?_,?_⟩
    · intro i
      rw [hw]
      simp [gram]
      ring
    intro i j hij
    rw [hw,hw]
    simp only [gram,Matrix.of_apply,ite_eq_right hij]
    ring
  rintro ⟨A,hs,hd,he⟩
  have hh : gram a x h = A := by
    ext i j
    simp only [gram,Matrix.of_apply]
    split
    · subst j
      rw [hd,hw]
      ring
    · rename_i hn
      have hv := he i j hn
      rw [hw,hw] at hv
      linarith
  rwa [hh]

theorem separator (a x w : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, x i = 1) (h : ℝ)
    (hw : ∀ i, w i = a i + h - 2*a i*x i) (hb : (∑ i, a i*x i^2) ≤ h)
    (L U : ι → ι → ℝ) (hd : ∀ i, L i i = 0 ∧ U i i = 0)
    (hc : ∀ i j, i ≠ j → L i j ≤ a i + a j ∧ a i + a j ≤ U i j) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card ι) (z : ι → EuclideanSpace ℝ (Fin m)),
      (∀ i, ‖z i‖^2 = w i) ∧ ∀ i j, L i j ≤ edm z i j ∧ edm z i j ≤ U i j := by
  obtain ⟨A,hp,hn,he⟩ := (criterion a x w ha hx h hw).mp hb
  apply (separator_iff _ _ _ _).mp
  refine ⟨A,⟨hp,hn,?_⟩,Matrix.rank_le_card_width _⟩
  intro i j
  by_cases hij : i = j
  · subst j
    constructor <;> linarith only [hd i,hn i]
  constructor <;> linarith only [he i j hij,hc i j hij]

/-- Sharp variance test within the regular simplex ansatz, with unequal squared radii. -/
theorem regular [Nonempty ι] (w : ι → ℝ) {a u : ℝ} (ha : 0 < a)
    (hu : ∑ i, w i = (Fintype.card ι:ℝ)*u) :
    ((∑ i, (w i-u)^2) / (4*a) ≤ u-a+a/(Fintype.card ι:ℝ)) ↔
    ∃ A : Matrix ι ι ℝ, A.PosSemidef ∧ (∀ i, A i i = w i) ∧
      ∀ i j, i ≠ j → w i + w j - 2*A i j = 2*a := by
  let n := (Fintype.card ι:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let x (i : ι) := 1/n - (w i-u)/(2*a)
  let h := u-a+2*a/n
  have hm : (∑ i, (w i-u)) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hu,sub_self]
  have hx : ∑ i, x i = 1 := by
    unfold x
    rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.sum_div,hm,Finset.card_univ,nsmul_eq_mul]
    change n*(1/n)-0/(2*a) = 1
    field_simp
    ring
  have hw (i : ι) : w i = a + h - 2*a*x i := by
    unfold h x
    field_simp
    ring
  have hh (i : ι) : a*x i^2 = a/n^2 - (w i-u)/n + (w i-u)^2/(4*a) := by
    unfold x
    field_simp
    ring
  have hb : ∑ i, a*x i^2 = a/n + (∑ i, (w i-u)^2)/(4*a) := by
    simp_rw [hh]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,← Finset.sum_div,hm,← Finset.sum_div,
      Finset.card_univ,nsmul_eq_mul]
    change n*(a/n^2)-0/n+_ = _
    field_simp
    ring
  have hp := criterion (fun _ => a) x w (fun _ => ha.le) hx h hw
  simp only [← two_mul a,hb] at hp
  rw [← hp]
  change _ ≤ u-a+a/n ↔ _ ≤ u-a+2*a/n
  rw [mul_div_assoc]
  constructor <;> intro hh' <;> linarith only [hh']

end Pencil

end KneserPoulsenHigherLiftSystems
