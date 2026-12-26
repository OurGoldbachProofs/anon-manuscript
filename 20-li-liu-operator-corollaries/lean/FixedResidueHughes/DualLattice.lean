import FixedResidueHughes.Lattice
import FixedResidueHughes.Levels

namespace FixedResidueHughes

theorem dualChange {K : Type} [Field K] (a b c d u v z t : K)
    (h : a*d-b*c ≠ 0) :
    (d*u-b*v)/(a*d-b*c)*(a*z+c*t) + (a*v-c*u)/(a*d-b*c)*(b*z+d*t)
      = u*z+v*t := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
  ring

theorem dualDegree {K : Type} [Field K] (a b c d u : K)
    (h : a*d-b*c ≠ 0) (k : a*b = 0) (hu : u ≠ 0) :
    (a*d+b*c)*u ≠ 0 := by
  apply mul_ne_zero _ hu
  rcases mul_eq_zero.mp k with rfl|rfl <;> simpa using h

theorem dualQuadratic {K : Type} [CommRing K] (a b c d u v : K) :
    (d*u-b*v)*(a*v-c*u) = -(a*b)*v^2+(a*d+b*c)*u*v-c*d*u^2 := by ring

/-- If each translate overlaps its successor then the entire orbit lies in the set. -/
theorem allTranslates {K : Type} [AddCommGroup K] (B : Finset K) (x t : K)
    (h : ∀ b ∈ B, b+t ∈ B) (hx : x ∈ B) (i : ℕ) : x+i • t ∈ B := by
  induction i with
  | zero => simpa
  | succ i ih => simpa [succ_nsmul,add_assoc] using h _ ih

theorem exposedRoot {K : Type} [Field K] (B : Finset K) (hne : B.Nonempty)
    (hB : B.card ≤ 8) (hp : ∀ i j : Fin 9, (i.val : K) = (j.val : K) → i=j)
    (t : K) (ht : t ≠ 0) : ∃ x ∈ B, x+t ∉ B := by
  classical
  by_contra! h
  obtain ⟨b,hb⟩ := hne
  let f : Fin 9 → K := fun i => b + i.val • t
  have hinj : Function.Injective f := by
    intro i j he
    apply hp
    apply mul_right_cancel₀ ht
    simpa [f,nsmul_eq_mul] using he
  have hs : Finset.univ.image f ⊆ B := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact allTranslates B b t h hb i.val
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] at hc
  omega

/-- Exact partition for the difficult dual box. -/
theorem dualWindow (η y ε g w a : ℚ)
    (he : ε ≤ 6/100000) (hy : y ≤ 4*(1251/50000)+9/100000)
    (hu : η ≤ 20001/200000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g
    let e := 3*a+m-j-n
    e ≤ 117/100000 ∧
    (-1/100000 ≤ e → 399/1000 < m ∧ m < 401/1000 ∧ j < 301/1000) := by
  dsimp only
  refine ⟨?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem dualBlocks (m j f u v w : ℚ)
    (hm : 399/1000 < m) 
    (hj : j < 301/1000) (hf' : f ≤ 2/1000)
    (hu : 89/1000 ≤ u) (hu' : u ≤ 891/10000)
    (hv : 81/1000 ≤ v) (hv' : v ≤ 811/10000)
    (hw : 79/1000 ≤ w) (hw' : w ≤ 791/10000) :
    let t := m-f-j
    let c := m-f-u-v-w
    let s : ℚ := 13/10000
    2*s < t-u ∧ 8*s < t-v ∧ 8*s < t-w ∧ 8*s < t-c/2 ∧ 8*s < c/2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem dualEasy (η y ε g w a : ℚ)
    (he : 0 < ε) (he' : ε ≤ 6/100000) (hy : y ≤ 4*(1251/50000)+9/100000)
    (hl : 3/100 ≤ η) (hu : η ≤ 20001/200000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : 0 ≤ a) (ha' : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g
    0 < j ∧ a+j < n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m ∧
      3*a+m-j-n < 13/10000 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem gaussianLevels : (10499/20000:ℚ) < 1/2+1251/50000 ∧
    (1/2+1251/50000:ℚ) > 21/40 := by norm_num

theorem conductorTrade (L a u : ℚ) (hu : 0 < u) (h : a*L=u^2) :
    2*u=u+a*L/u := by rw [h]; field_simp; ring

theorem densityWeight (q t L σ : ℚ) (hu : 12*(q+t) ≤ L) (hs : σ ≤ 1) :
    6*(q+t)*(1-σ)-L*(1-σ)-q ≤ -(L/2)*(1-σ)-q := by
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hs)]

theorem stripCounterexample (n : ℚ) (hn : 1 < n) :
    0 < 1/n ∧ 1/n ≤ 1 ∧ n+n^2*(1/n)=2*n ∧
      ((2*n)^3 < (n^2)^2 ↔ 8 < n) := by
  have hp : 0 < n := by linarith
  refine ⟨by positivity, (div_le_one hp).mpr hn.le, ?_, ?_⟩
  · field_simp
    ring
  · rw [show (2*n)^3=8*n^3 by ring, show (n^2)^2=n*n^3 by ring]
    exact mul_lt_mul_iff_left₀ (by positivity)

end FixedResidueHughes
