import AlgebraicLifting.EffectiveNS.BiIncidence

/-! Move a point off the coordinate boundary while keeping a chosen corner monomial one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped Classical

variable {d : Degrees} {K : Type} [Field K]

def Normal (x : Coord → K) : Prop :=
  ∀ j, x (.inl j) = 1 ∨ x (.inl j) = 0 ∧ x (.inr j) = 1

theorem normalize {x : Coord → K} (hx : Admissible x) :
    ∃ u, Normal (rescale (Sum.elim id id) u x) := by
  refine ⟨fun j => if x (.inl j) = 0 then (x (.inr j))⁻¹ else (x (.inl j))⁻¹, fun j => ?_⟩
  by_cases he : x (.inl j) = 0
  · have hn : x (.inr j) ≠ 0 := by
      obtain ⟨i,hi,hn⟩ := hx j
      cases i with
      | inl k =>
        change k = j at hi
        exact (hn (hi ▸ he)).elim
      | inr k =>
        change k = j at hi
        exact hi ▸ hn
    right
    simp [rescale,he,hn]
  left
  simp [rescale,he]

def corner (d : Degrees) (x : Coord → K) (i : Fin 3) : Slot d i :=
  (if x (.inl 0) = 0 then Fin.last _ else 0, if x (.inl 1) = 0 then Fin.last _ else 0)

def path (x : Coord → K) (t : K) : Coord → K :=
  Sum.elim (fun j => if x (.inl j) = 0 then t else x (.inl j)) (x ∘ Sum.inr)

theorem path_zero (x : Coord → K) : path x 0 = x := by
  funext i
  cases i with
  | inl j => by_cases h : x (.inl j) = 0 <;> simp [path,h]
  | inr _ => rfl

theorem path_corner {x : Coord → K} (hx : Normal x) (t : K) (i : Fin 3) :
    term d i (corner d x i) (path x t) = 1 := by
  rcases hx 0 with h|⟨h,a⟩ <;> rcases hx 1 with g|⟨g,b⟩ <;>
    simp_all [term,corner,path]

theorem boundary_vanishes [Infinite K] {q : CoeffRing d} (hq : incidence d q = 0)
    (c : Index d → K) (x : Coord → K) (hx : Normal x)
    (hz : ∀ i, key d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  let y : Coord → Polynomial K := Sum.elim
    (fun j => if x (.inl j) = 0 then Polynomial.X else Polynomial.C (x (.inl j)))
    (Polynomial.C ∘ x ∘ Sum.inr)
  let k := corner d x
  let c' (a : Index d) : Polynomial K :=
    if key d a.1 ∈ q.vars then solve k (Polynomial.C ∘ c) y a else Polynomial.C (c a)
  let w (t : K) := Polynomial.evalRingHom t ∘ c'
  have he (t : K) (i : Fin 3) (e : Slot d i) : w t ⟨i,e⟩ =
      if key d i ∈ q.vars then solve k c (path x t) ⟨i,e⟩ else c ⟨i,e⟩ := by
    have hy : Polynomial.evalRingHom t ∘ y = path x t := by
      funext a
      cases a with
      | inl j => by_cases h : x (.inl j) = 0 <;> simp [path,y,h]
      | inr _ => simp [path,y]
    have hm : Polynomial.evalRingHom t ∘ Polynomial.C ∘ c = c := by ext; simp
    unfold w
    simp only [Function.comp_apply,c',apply_ite]
    have h := congrFun (map_solve (Polynomial.evalRingHom t) k (Polynomial.C ∘ c) y) ⟨i,e⟩
    rw [hy,hm] at h
    by_cases hi : key d i ∈ q.vars
    · simpa [hi] using h
    simp [hi]
  have h0 : w 0 = c := by
    funext a
    obtain ⟨i,e⟩ := a
    rw [he]
    split
    · next hi =>
      apply solve_of_zero
      · exact path_corner hx _ _
      rw [path_zero]
      exact hz i hi
    rfl
  have h1 (t : K) (ht : t ≠ 0) : spec (w t) q = 0 := by
    apply chart_vanishes hq _ (path x t)
    · intro j
      by_cases h : x (.inl j) = 0 <;> simp [path,ht,h]
    intro i hi
    refine Eq.trans ?_ (solve_value k c (path x t) i (path_corner hx _ _))
    apply sum_congr rfl
    intro e _
    rw [he, ite_eq_left hi]
  let p := spec c' q
  have hp : p * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht,mul_zero]
    change Polynomial.evalRingHom t (spec c' q) * _ = _
    rw [map_spec,h1 t ht,zero_mul]
  have hp' := congrArg (Polynomial.evalRingHom 0) ((mul_eq_zero.mp hp).resolve_right
    Polynomial.X_ne_zero)
  unfold w at h0
  rw [map_zero,show p = spec c' q from rfl,map_spec,h0] at hp'
  exact hp'

theorem projective_vanishes [Infinite K] {q : CoeffRing d} (hq : incidence d q = 0)
    (c : Index d → K) (x : Coord → K) (hx : Admissible x)
    (hz : ∀ i, key d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  obtain ⟨u,hu⟩ := normalize hx
  apply boundary_vanishes hq c _ hu
  intro i hi
  rw [value_rescale,hz i hi,mul_zero]

end AlgebraicLifting.EffectiveNS.Biprojective
