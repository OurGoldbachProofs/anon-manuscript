import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable {E P R : Type*} [Fintype E] [Fintype P] [Fintype R]

/-- Fix one input for many surjective additive maps at once.  Their targets may
also vary with the map.  The bound counts every fiber by an exact translation. -/
theorem choose_fiber [AddGroup P] [AddGroup R]
    (f : E → P →+ R) (hf : ∀ t, Function.Surjective (f t)) (b : E → R) :
    ∃ (p : P) (S : Finset E), Fintype.card E ≤ S.card * Fintype.card R ∧
      ∀ t ∈ S, f t p = b t := by
  classical
  choose g hg using hf
  let T (p : P) := {t : E // f t p = b t}
  let fix (t : E) (p : P) := p - g t (f t p) + g t (b t)
  have hfix (t : E) (p : P) : f t (fix t p) = b t := by
    simp [fix, hg]
  let j : P × E → (Σ p, T p) × R :=
    fun ⟨p, t⟩ => (⟨fix t p, t, hfix t p⟩, f t p)
  let inv : (Σ p, T p) × R → P × E :=
    fun ⟨⟨p, t⟩, r⟩ => (p - g t.val (b t.val) + g t.val r, t.val)
  have hleft : Function.LeftInverse inv j := by
    rintro ⟨p,t⟩
    simp [inv, j, fix]
  obtain ⟨p, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun p => Fintype.card (T p)) Finset.univ_nonempty
  have hle := Fintype.card_le_of_injective j hleft.injective
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma] at hle
  have hs : ∑ q : P, Fintype.card (T q) ≤ Fintype.card P * Fintype.card (T p) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) hm
  replace hle := hle.trans (Nat.mul_le_mul_right (Fintype.card R) hs)
  rw [Nat.mul_assoc] at hle
  replace hle := Nat.le_of_mul_le_mul_left hle Fintype.card_pos
  refine ⟨p, Finset.univ.filter (fun t => f t p = b t), ?_, fun t ht => (Finset.mem_filter.mp ht).2⟩
  simpa [T, Fintype.card_subtype] using hle

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem matrix_left_inverse (X : Matrix ι κ K) (h : LinearIndependent K X.col) :
    ∃ P : Matrix κ ι K, P * X = 1 := by
  classical
  have hinj : Function.Injective (Matrix.toLin' X) := Matrix.mulVec_injective_iff.mpr h
  obtain ⟨f, he⟩ := (Matrix.toLin' X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
    using congrArg LinearMap.toMatrix' he

variable [Fintype K]

theorem choose_projection_of_inverse (X : E → Matrix ι κ K)
    (h : ∀ t, ∃ P : Matrix κ ι K, P * X t = 1) :
    ∃ (P : Matrix κ ι K) (S : Finset E),
      Fintype.card E ≤ S.card * Fintype.card K ^ (Fintype.card κ * Fintype.card κ) ∧
      ∀ t ∈ S, P * X t = 1 := by
  classical
  let f (t : E) : Matrix κ ι K →+ Matrix κ κ K :=
    { toFun := fun P => P * X t
      map_zero' := Matrix.zero_mul _
      map_add' := fun _ _ => Matrix.add_mul _ _ _ }
  have hf (t : E) : Function.Surjective (f t) := by
    obtain ⟨P, hp⟩ := h t
    intro b
    exact ⟨b * P, by change b * P * X t = b; rw [Matrix.mul_assoc, hp, Matrix.mul_one]⟩
  obtain ⟨P, S, hs, hit⟩ := choose_fiber f hf (fun _ => 1)
  refine ⟨P, S, ?_, hit⟩
  have hk : Fintype.card (Matrix κ κ K) = Fintype.card K ^ (Fintype.card κ * Fintype.card κ) := by
    simpa only [Nat.card_eq_fintype_card] using Matrix.card_matrix (m := κ) (n := κ) (α := K)
  rw [hk] at hs
  exact hs

/-- A fixed matrix is a simultaneous left inverse for at least a q^(-s²)
fraction of the given family of independent s-tuples. -/
theorem choose_projection (X : E → Matrix ι κ K) (h : ∀ t, LinearIndependent K (X t).col) :
    ∃ (P : Matrix κ ι K) (S : Finset E),
      Fintype.card E ≤ S.card * Fintype.card K ^ (Fintype.card κ * Fintype.card κ) ∧
      ∀ t ∈ S, P * X t = 1 :=
  choose_projection_of_inverse X (fun t => matrix_left_inverse (X t) (h t))

theorem choose_right_projection (X : E → Matrix κ ι K) (h : ∀ t, LinearIndependent K (X t).row) :
    ∃ (U : Matrix ι κ K) (S : Finset E),
      Fintype.card E ≤ S.card * Fintype.card K ^ (Fintype.card κ * Fintype.card κ) ∧
      ∀ t ∈ S, X t * U = 1 := by
  obtain ⟨P,S,hS,hP⟩ := choose_projection (fun t => (X t).transpose)
    (fun t => by rw [Matrix.col_transpose]; exact h t)
  refine ⟨P.transpose,S,hS,?_⟩
  intro t ht
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
    congrArg Matrix.transpose (hP t ht)

/-- Simultaneously fix the support projection and two families of column
combinations. The two sample spaces of tails need not have the same size. -/
theorem choose_three_projections {τ β σ : Type*} [Fintype τ] [Fintype β] [Fintype σ]
    [DecidableEq β]
    (X : E → Matrix ι κ K) (Y : E → Matrix κ τ K) (Z : E → Matrix β σ K)
    (hx : ∀ t, LinearIndependent K (X t).col)
    (hy : ∀ t, LinearIndependent K (Y t).row)
    (hz : ∀ t, LinearIndependent K (Z t).row) :
    ∃ (P : Matrix κ ι K) (U : Matrix τ κ K) (V : Matrix σ β K) (S : Finset E),
      Fintype.card E ≤ S.card * Fintype.card K ^
        (Fintype.card κ * Fintype.card κ + Fintype.card κ * Fintype.card κ +
          Fintype.card β * Fintype.card β) ∧
      ∀ t ∈ S, P * X t = 1 ∧ Y t * U = 1 ∧ Z t * V = 1 := by
  obtain ⟨P, S, hs, he⟩ := choose_projection X hx
  obtain ⟨U, T, ht, hf⟩ := choose_right_projection (fun t : S => Y t) (fun t => hy t)
  obtain ⟨V, R, hr, hg⟩ := choose_right_projection (fun t : T => Z t.val.val) (fun t => hz t.val.val)
  let j : T ↪ E :=
    ⟨fun t => t.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  refine ⟨P,U,V,R.map j,?_,?_⟩
  · rw [Fintype.card_coe] at ht hr
    rw [Finset.card_map, pow_add, pow_add]
    refine hs.trans ((Nat.mul_le_mul_right _ ht).trans ?_)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans ?_
    exact le_of_eq (by ac_rfl)
  · intro t h
    obtain ⟨r,hR,rfl⟩ := Finset.mem_map.mp h
    exact ⟨he _ r.val.property, hf _ r.property, hg _ hR⟩

/-- The same argument for any finite number of independently chosen
projections. Different tests can use different row and column sets. -/
theorem choose_projections {J : Type*} [Fintype J] {I D : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (X : E → ∀ j, Matrix (I j) (D j) K)
    (h : ∀ t j, LinearIndependent K (X t j).col) :
    ∃ (P : ∀ j, Matrix (D j) (I j) K) (S : Finset E),
      Fintype.card E ≤ S.card * Fintype.card K ^
        (∑ j, Fintype.card (D j) * Fintype.card (D j)) ∧
      ∀ t ∈ S, ∀ j, P j * X t j = 1 := by
  classical
  let f (t : E) : (∀ j, Matrix (D j) (I j) K) →+ (∀ j, Matrix (D j) (D j) K) :=
    { toFun := fun P j => P j * X t j
      map_zero' := funext fun j => Matrix.zero_mul _
      map_add' := fun P Q => funext fun j => Matrix.add_mul (P j) (Q j) _ }
  have hf (t : E) : Function.Surjective (f t) := by
    choose P hp using fun j => matrix_left_inverse (X t j) (h t j)
    intro b
    refine ⟨fun j => b j * P j, ?_⟩
    funext j
    change b j * P j * X t j = b j
    rw [Matrix.mul_assoc, hp, Matrix.mul_one]
  obtain ⟨P, S, hs, hit⟩ := choose_fiber f hf (fun _ _ => 1)
  refine ⟨P, S, ?_, fun t ht j => congrFun (hit t ht) j⟩
  have hk (j : J) : Fintype.card (Matrix (D j) (D j) K) =
      Fintype.card K ^ (Fintype.card (D j) * Fintype.card (D j)) := by
    simpa only [Nat.card_eq_fintype_card] using Matrix.card_matrix (m := D j) (n := D j) (α := K)
  simpa only [Fintype.card_pi, hk, Finset.prod_pow_eq_pow_sum] using hs

end TensorRigidity.Separate
