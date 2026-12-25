import PoissonMaster.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace PoissonMaster.Conductors

def kim : ℝ := 7/64

theorem kimSarnak :
    2*kim < 1/4 ∧ 8*kim < 1 ∧ 1-4*(1/2-2*kim) < 0 ∧
    3*(1/2-kim) > 1 ∧ 1/3+kim < 1/2 ∧ 1/2+kim-1 < 0 ∧ 2*kim-1 < 0 ∧
    3*(1/2-2*kim) < 1 ∧
    ∀ j : ℝ, 3 ≤ j → 1-j+j*kim ≤ -j/2 := by
  norm_num [kim]
  intro j hj
  linarith

def band (β d x : ℝ) := β*x/(1+d*x)

theorem band_iff {β d x c : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (h : d*c < β) :
    c < band β d x ↔ c/(β-d*c) < x := by
  unfold band
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hi <;> linarith only [hi]

theorem band_finite {β d c : ℝ} (hd : 0 ≤ d) (hc : 0 < c) :
    (∃ x : ℝ, 0 ≤ x ∧ c < band β d x) ↔ d*c < β := by
  constructor
  · rintro ⟨x,hx,h⟩
    unfold band at h
    rw [lt_div_iff₀ (by positivity)] at h
    by_contra! hbad
    linarith only [h, hc, mul_le_mul_of_nonneg_right hbad hx]
  · intro h
    have hp := sub_pos.mpr h
    refine ⟨c/(β-d*c)+1, by positivity, ?_⟩
    rw [band_iff hd (by positivity) h]
    linarith

theorem trial_upper {k c : ℚ} (hk : 0 < k) (hc : 0 < c) :
    wall (k:ℝ) ≤ (trial k c : ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have h := flatOptimal k c hk'
  rw [div_le_div_iff₀ (by positivity) (wallRoot _ hk').1] at h
  unfold trial; push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem projected_walls : wall (5/2) < 186141/500000 ∧ wall (3/2) < 280777/500000 := by
  obtain ⟨h,_,_,_,_,g,_⟩ := projected
  have hu := (trial_upper (k := 5/2) (c := 9307/25000) (by norm_num) (by norm_num)).trans_lt
    ((Rat.cast_lt (K := ℝ)).mpr h)
  have hv := (trial_upper (k := 3/2) (c := 11231/20000) (by norm_num) (by norm_num)).trans_lt
    ((Rat.cast_lt (K := ℝ)).mpr g)
  push_cast at hu hv
  exact ⟨hu,hv⟩

theorem glRanks (d : ℕ) :
    (∃ x : ℝ, 0 ≤ x ∧ wall (5/2) < band 2 d x) ↔ d ≤ 5 := by
  obtain ⟨hp,he⟩ := wallRoot (5/2) (by norm_num)
  have hlow : 1/3 < wall (5/2) := by
    by_contra! hbad
    nlinarith only [he,hp,hbad,mul_nonneg hp.le (sub_nonneg.mpr hbad)]
  rw [band_finite (by positivity) hp]
  constructor
  · intro h
    by_contra! hbad
    have hd : (6:ℝ) ≤ d := by exact_mod_cast hbad
    linarith only [h,hlow,mul_le_mul_of_nonneg_right hd hp.le]
  · intro h
    have hd : (d:ℝ) ≤ 5 := by exact_mod_cast h
    linarith only [projected_walls.1,mul_le_mul_of_nonneg_right hd hp.le]

theorem projected_iff {c θ x : ℝ} (hc : c < 1) (hx : 0 ≤ x) :
    c < (2*x-θ)/(1+2*x) ↔ (θ+c)/(2*(1-c)) < x := by
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by linarith : 0 < 2*(1-c))]
  constructor <;> intro h <;> linarith only [h]

theorem level_support {M C θ x c : ℝ} (hC : 1 < C) (hM : 0 < M) (h : M ≤ C ^ θ)
    (hc : c < 1) (hx : 0 ≤ x) (ht : (θ+c)/(2*(1-c)) < x) :
    c < (2*x-Real.log M/Real.log C)/(1+2*x) := by
  have hlog := Real.log_le_log hM h
  rw [Real.log_rpow (by linarith : 0 < C)] at hlog
  have hθ := (div_le_iff₀ (Real.log_pos hC)).mpr hlog
  apply ((projected_iff hc hx).mpr ht).trans_le
  exact div_le_div_of_nonneg_right (sub_le_sub_left hθ _) (by positivity)

theorem projection_thresholds :
    (1+wall (3/2))/(2*(1-wall (3/2))) < 17808/10000 ∧
    (1+wall (5/2))/(2*(1-wall (5/2))) < 10931/10000 ∧
    wall (3/2)/(2*(1-wall (3/2))) < 6404/10000 ∧
    wall (5/2)/(2*(1-wall (5/2))) < 29654/100000 ∧
    (1/25+wall (5/2))/(2*(1-wall (5/2))) < 1/3 := by
  obtain ⟨hu,hv⟩ := projected_walls
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [div_lt_iff₀ (by linarith)] <;> linarith

theorem uspBands :
    wall (5/2) < band 2 3 (42154/100000) ∧
    wall (5/2) < band 2 4 (729/1000) ∧
    wall (5/2) < band 2 2 (29654/100000) := by
  have := projected_walls.1
  unfold band
  constructor
  · linarith
  constructor <;> linarith

/-- For determinant-one two-dimensional parameters with trace u. -/
def U₂ {R : Type*} [CommRing R] (u : R) := u^2-1
def U₄ {R : Type*} [CommRing R] (u : R) := u^4-3*u^2+1

theorem symTrace {R : Type*} [CommRing R] (z w : R) (hw : z*w = 1) :
    U₂ (z+w) = z^2 + 1 + w^2 ∧
    U₄ (z+w) = z^4 + z^2 + 1 + w^2 + w^4 ∧
    U₂ (z^2+w^2) = z^4 + 1 + w^4 := by
  unfold U₂ U₄
  constructor
  · linear_combination 2*hw
  constructor
  · linear_combination (4*z^2+6*z*w+4*w^2)*hw
  · linear_combination 2*(z*w+1)*hw

theorem symSquare_table (u : ℂ) :
    U₂ u ^ 2 = 1 + U₂ u + U₄ u ∧
    U₂ (u^2-2) = 1 + U₄ u - U₂ u ∧
    (U₂ u ^ 2 + U₂ (u^2-2))/2 = 1 + U₄ u := by
  unfold U₂ U₄
  constructor
  · ring
  constructor <;> ring

theorem spinRoot (W χ : ℂ) (hlift : W*χ = 1) (hfour : χ^4 = 1) :
    W = χ⁻¹ ∧ χ⁻¹ = χ^3 := by
  have hn : χ ≠ 0 := by intro h; simp [h] at hlift
  constructor
  · apply (mul_right_cancel₀ hn)
    rw [hlift, inv_mul_cancel₀ hn]
  · apply (mul_right_cancel₀ hn)
    rw [inv_mul_cancel₀ hn, ← pow_succ]
    exact hfour.symm

theorem spinSign (W χ : ℂ) (hlift : W*χ = 1) (hsign : χ = 1 ∨ χ = -1) :
    W = χ⁻¹ ∧ χ⁻¹ = χ^3 :=
  spinRoot W χ hlift (by rcases hsign with h|h <;> norm_num [h])

theorem tensor_characters (u v : ℂ) :
    ((u*v)^2+(u^2-2)*(v^2-2))/2 = U₂ u * U₂ v + 1 ∧
    ((u*v)^2-(u^2-2)*(v^2-2))/2 = U₂ u + U₂ v := by
  unfold U₂
  constructor <;> ring

theorem tensor_dimensions :
    Nat.choose (4+1) 2 = Nat.choose (2+1) 2 * Nat.choose (2+1) 2 + 1 ∧
    Nat.choose 4 2 = Nat.choose (2+1) 2 + Nat.choose (2+1) 2 ∧
    Nat.choose 5 2 = 10 ∧ Nat.choose 4 2 = 6 := by decide +kernel

end PoissonMaster.Conductors
