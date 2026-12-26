import TwistCompatibility.Elliptic.SharpCounts.EqFree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable {m g l a b k d : ℕ}

structure Axis (K : Type) [Field K] where
  a : K
  b : K
  c : K
  d : K
  symp : a*d+b*c = 1

def standard (K : Type) [Field K] : Axis K := ⟨1,0,0,1,by simp⟩

def Aligned (e : Axis K) (r s : Col K m) (n : ℕ) : Prop :=
  (∀ j, r j * e.b + s j * e.d = 0) ∨ (n ≤ 1 ∧ e = standard K)

theorem axis (r s : Col K m) (h : d ≤ 1 ∨ m ≤ 1) : ∃ e : Axis K, Aligned e r s d := by
  rcases h with h|h
  · exact ⟨standard K,.inr ⟨h,rfl⟩⟩
  by_cases hm : m = 0
  · subst m
    exact ⟨standard K,.inl (fun j => Fin.elim0 j)⟩
  obtain rfl : m = 1 := by omega
  by_cases h0 : r 0 = 0
  · exact ⟨⟨0,1,1,0,by simp⟩,.inl fun j => by rw [Subsingleton.elim j 0]; simp [h0]⟩
  refine ⟨⟨1,-s 0 / r 0,0,1,by simp⟩,.inl fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  simp [mul_div_cancel₀ _ h0]

variable [CharP K 2]

theorem line {p q u v r s : K} (h : p ≠ 0 ∨ q ≠ 0)
    (he : u*q+v*p+(r*p+s*q)^2 = 0) :
    ∃ t : K, u = t*p + s*(r*p+s*q) ∧ v = t*q + r*(r*p+s*q) := by
  rcases h with h|h
  · refine ⟨(u-s*(r*p+s*q))/p,by rw [div_mul_cancel₀ _ h,sub_add_cancel],?_⟩
    field_simp
    grind
  refine ⟨(v-r*(r*p+s*q))/q,?_,by rw [div_mul_cancel₀ _ h,sub_add_cancel]⟩
  field_simp
  grind

theorem change_axis (e : Axis K) (x y : Col K d) :
    ∃ u v : Col K d, x = e.a • u + e.b • v ∧ y = e.c • u + e.d • v := by
  refine ⟨e.d • x + e.b • y,e.c • x + e.a • y,?_,?_⟩
  all_goals
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h := e.symp
    grind

/-- Independent upper coordinates after imposing the output equations. -/
structure Slice (K : Type) [Field K] (n d : ℕ) where
  Z : Matrix (Fin n) (Fin d) K
  i : Fin d → Fin n
  section_eq : ∀ x j, (Z *ᵥ x) (i j) = x j
  x₀ : Col K n
  y₀ : Col K n

omit [CharP K 2] in
theorem slicing (Y : Matrix (Fin g) (Fin n) K) (hy : LinearIndependent K Y.row)
    (x₀ y₀ : Col K n) :
    ∃ d, n = g+d ∧ ∃ S : Slice K n d, ∀ x y, Y *ᵥ x = Y *ᵥ x₀ → Y *ᵥ y = Y *ᵥ y₀ →
      ∃ u v, x = S.x₀ + S.Z *ᵥ u ∧ y = S.y₀ + S.Z *ᵥ v := by
  obtain ⟨d,e,hi,_⟩ := column_split Y
  let P := Y.submatrix id (e ∘ Sum.inl)
  let Q := Y.submatrix id (e ∘ Sum.inr)
  obtain ⟨R,hr⟩ := projection P hi
  let Z := Matrix.of fun i j => Sum.elim (fun a => -(R*Q) a j)
    (fun a => (1 : Matrix (Fin d) (Fin d) K) a j) (e.symm i)
  have zp (x : Col K d) (i : Fin Y.rank) :
      (Z *ᵥ x) (e (.inl i)) = -(R *ᵥ Q *ᵥ x) i := by
    rw [mulVec_mulVec]
    simp [Z,mulVec,dotProduct]
  have zq (x : Col K d) (i : Fin d) : (Z *ᵥ x) (e (.inr i)) = x i := by
    change dotProduct (Z (e (.inr i))) x = _
    rw [show Z (e (.inr i)) = (1 : Matrix (Fin d) (Fin d) K) i by ext; simp [Z]]
    exact congrFun (one_mulVec x) i
  have sol (x : Col K n) (h : Y *ᵥ x = 0) : Z *ᵥ (x ∘ e ∘ Sum.inr) = x := by
    rw [split_vector Y e] at h
    have t := congrArg R.mulVec h
    change R *ᵥ (P *ᵥ _ + Q *ᵥ _) = R *ᵥ 0 at t
    rw [mulVec_add,hr,mulVec_zero,add_eq_zero_iff_eq_neg] at t
    funext i
    obtain ⟨j|j,rfl⟩ := e.surjective i
    · rw [zp]
      exact (congrFun t j).symm
    exact zq _ _
  refine ⟨d,by simpa [hy.rank_matrix (M := Y)] using (Fintype.card_congr e).symm,
    ⟨Z,e ∘ Sum.inr,zq,x₀,y₀⟩,fun x y hx hy' => ⟨(x-x₀) ∘ e ∘ Sum.inr,(y-y₀) ∘ e ∘ Sum.inr,?_,?_⟩⟩
  · exact (add_sub_cancel x₀ x).symm.trans (congrArg (x₀ + ·) (sol (x-x₀)
      (by rw [mulVec_sub,hx,sub_self])).symm)
  · exact (add_sub_cancel y₀ y).symm.trans (congrArg (y₀ + ·) (sol (y-y₀)
      (by rw [mulVec_sub,hy',sub_self])).symm)

end TwistCompatibility.Elliptic.SharpCounts
