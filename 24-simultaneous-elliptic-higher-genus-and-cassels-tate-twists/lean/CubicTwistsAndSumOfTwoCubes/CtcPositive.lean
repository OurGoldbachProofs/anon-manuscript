module
public import CubicTwistsAndSumOfTwoCubes.CtcTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def PositiveSum (n : ℕ) := ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x^3+y^3=n

lemma noncube {n : ℕ} (hf : CubeFree n) (hn : n ≠ 1) (x : ℚ) :
    x^3 ≠ (n:ℚ) := by
  intro e
  apply hn
  apply cube_rigidity hf free_one (x^2)
  rw [show (x^2)^3 = (x^3)^2 by ring,e]
  norm_num

lemma mixed_parameter {n : ℕ} (hf : CubeFree n) (hn : n ≠ 1)
    (h : SumCubes n) (bad : ¬PositiveSum n) :
    ∃ x u : ℚ, 0 < x ∧ 0 < u ∧ u < 1 ∧ x^3*(1-u^3)=n := by
  have pn : (0:ℚ) < n := by exact_mod_cast hf.1
  have aux (x y : ℚ) (e : x^3+y^3=n) (hy : y ≤ 0) :
      ∃ a u : ℚ, 0 < a ∧ 0 < u ∧ u < 1 ∧ a^3*(1-u^3)=n := by
    have hy' : y < 0 := hy.lt_of_ne (fun he => noncube hf hn x (by simpa [he] using e))
    have hx : -y < x := by
      by_contra! hl
      have := (Odd.strictMono_pow (n := 3) (by decide : Odd 3) (R := ℚ)).monotone hl
      linarith
    have hpos : 0 < x := by linarith
    refine ⟨x,-y/x,hpos,div_pos (neg_pos.mpr hy') hpos,(div_lt_one hpos).mpr hx,?_⟩
    field_simp
    linarith
  obtain ⟨x,y,e⟩ := h
  by_cases hy : 0 < y
  · exact aux y x (by rwa [add_comm]) (le_of_not_gt (fun hx => bad ⟨x,y,hx,hy,e⟩))
  exact aux x y e (le_of_not_gt hy)

/-- If the third intersection with the tangent is mixed again, the gap at 1 doubles. -/
lemma tangent_step {n : ℕ} (hf : CubeFree n) (hn : n ≠ 1) (bad : ¬PositiveSum n)
    {x u : ℚ} (hx : 0 < x) (hu : 0 < u) (hl : u < 1) (e : x^3*(1-u^3)=n) :
    ∃ z v : ℚ, 0 < z ∧ 0 < v ∧ v < 1 ∧ z^3*(1-v^3)=n ∧ 2*(1-u) ≤ 1-v := by
  have h3 : u^3 < 1 := pow_lt_one₀ hu.le hl (by decide)
  have hp : 0 < 2-u^3 := by linarith
  let z := x*u*(2-u^3)/(1+u^3)
  let a := x*(1-2*u^3)/(1+u^3)
  have hz : 0 < z := by unfold z; positivity
  have eq : z^3+a^3 = n := by
    rw [← e]
    unfold z a
    field_simp
    ring
  have ha : a < 0 := by
    by_contra! h
    have ne : a ≠ 0 := fun h0 => noncube hf hn z (by simpa [h0] using eq)
    exact bad ⟨z,a,hz,h.lt_of_ne ne.symm,eq⟩
  have bound : -a/z ≤ 2*u-1 := by
    rw [div_le_iff₀ hz]
    unfold z a
    field_simp
    have hp' : 0 ≤ 2*u^4 + u^3 + 3*u^2 - u + 1 := by
      nlinarith [sq_nonneg (u-1),show 0 ≤ u^3 by positivity, sq_nonneg (u^2)]
    linarith [mul_nonneg (sub_nonneg.mpr hl.le) hp']
  refine ⟨z,-a/z,hz,div_pos (neg_pos.mpr ha) hz,by linarith,?_,by linarith⟩
  field_simp
  linarith

theorem positive_iff {n : ℕ} (hf : CubeFree n) (hn : n ≠ 1) :
    PositiveSum n ↔ SumCubes n := by
  refine ⟨fun ⟨x,y,_,_,e⟩ => ⟨x,y,e⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,u,hx,hu,hl,e⟩ := mixed_parameter hf hn h bad
  have gap (k : ℕ) : ∃ z v : ℚ, 0 < z ∧ 0 < v ∧ v < 1 ∧ z^3*(1-v^3)=n ∧
      (2:ℚ)^k*(1-u) ≤ 1-v := by
    induction k with
    | zero => exact ⟨x,u,hx,hu,hl,e,by simp⟩
    | succ k ih =>
      obtain ⟨z,v,hz,hv,hv',eq,g⟩ := ih
      obtain ⟨a,w,ha,hw,hw',ea,t⟩ := tangent_step hf hn bad hz hv hv' eq
      exact ⟨a,w,ha,hw,hw',ea,by rw [pow_succ]; linarith⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(1-u)) (by norm_num : (1:ℚ) < 2)
  obtain ⟨z,v,_,hv,_,_,g⟩ := gap k
  linarith [(div_lt_iff₀ (by linarith : 0 < 1-u)).mp hk]

end CubicTwistsAndSumOfTwoCubes
