import TwistCompatibility.Elliptic.Boundary.EqSystem

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.System
open Matrix Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] [Fintype K] [CharP K 2]
  {n m g l : ℕ} (A : System K n m g l)

def summand (w : Col K l) (p : Freq K n m) (z : Args K n m) : ℤ :=
  if A.admissible z.1 z.2.1 then χ (A.phaseValue w p z) else 0

def contribution (w : Col K l) (p : Freq K n m) := ∑ z, A.summand w p z

/-- Exact orthogonality for the simultaneous quadratic fiber with its
two prescribed outputs and all the nonvanishing conditions. -/
theorem expansion :
    (Nat.card {z // A.good z} : ℤ) * (Fintype.card K : ℤ)^(n+m+l) =
      ∑ w, ∑ p, A.contribution w p := by
  unfold contribution
  conv_rhs =>
    arg 2; ext
    rw [sum_comm]
  rw [sum_comm,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : A.admissible z.1 z.2.1
  · simp only [Fintype.sum_prod_type,summand,phaseValue,good,h,true_and,↓reduceIte,
      χ_add,← mul_sum,← sum_mul,orth,Fintype.card_fin,pow_add]
    split_ifs <;> first | ring1 | tauto
  · simp [summand,good,h]

omit [Fintype K] [CharP K 2] in
theorem rows_eq (Y : Matrix (Fin g) (Fin n) K) (D : Matrix (Fin m) (Fin n) K)
    (x : Col K n) (a : Col K g) (b : Col K m) :
    fromRows Y D *ᵥ x = Sum.elim a b ↔ Y *ᵥ x = a ∧ D *ᵥ x = b := by
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i <;> rfl

omit [Fintype K] [CharP K 2] in
theorem mask_eq (x y : Col K n) :
    affineMask (fromRows A.B A.P) (Sum.elim A.bx A.px) (Sum.elim A.by' A.py) univ x y =
      if (∀ j, (A.B *ᵥ x) j ≠ A.bx j ∨ (A.B *ᵥ y) j ≠ A.by' j) ∧
        (∀ i, (A.P *ᵥ x) i ≠ A.px i ∨ (A.P *ᵥ y) i ≠ A.py i) then 1 else 0 := by
  unfold affineMask
  simp only [mem_univ,forall_const,Sum.forall]
  rfl

theorem character (w : Col K l) (p : Freq K n m) (x y : Col K n) (u v : Col K m) :
    let F := A.family w
    χ (A.phaseValue w p (x,y,u,v)) =
      χ (y ⬝ᵥ F.M p.1 *ᵥ x + A.fx w p x + A.fy w p y) *
      χ (u ⬝ᵥ (F.D p.1 p.2 *ᵥ y + (F.b p.1 + diagonal p.2 *ᵥ F.by'))) *
      χ (v ⬝ᵥ (F.D p.1 p.2 *ᵥ x + (F.a p.1 + diagonal p.2 *ᵥ F.bx))) := by
  simp only [split_phase,family,dotProduct_add,χ_add,χ_sq]
  ring

set_option maxHeartbeats 700000 in
theorem eliminate (w : Col K l) (p : Freq K n m) :
    A.contribution w p = (A.family w).term p (A.fx w p) (A.fy w p) A.P A.px A.py := by
  let F := A.family w
  unfold contribution Family.term gated
  simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have eq (z t : Col K m) : z+t = 0 ↔ z = t := by
    rw [add_eq_zero_iff_eq_neg,show -t = t by ext; exact CharTwo.neg_eq _]
  have ea : F.C p *ᵥ x = F.ax p ↔
      A.Y *ᵥ x = A.cx ∧ F.D p.1 p.2 *ᵥ x = F.a p.1 + diagonal p.2 *ᵥ F.bx :=
    rows_eq _ _ _ _ _
  have eb : F.C p *ᵥ y = F.ay p ↔
      A.Y *ᵥ y = A.cy ∧ F.D p.1 p.2 *ᵥ y = F.b p.1 + diagonal p.2 *ᵥ F.by' :=
    rows_eq _ _ _ _ _
  have em : affineMask (fromRows F.B A.P) (Sum.elim F.bx A.px)
      (Sum.elim F.by' A.py) univ x y = _ := A.mask_eq x y
  simp only [← show F = A.family w from rfl,ea,eb,em,summand]
  by_cases h : A.admissible x y
  · simp only [ite_eq_left h]
    obtain ⟨hx,hy,hmask⟩ := h
    rw [ite_eq_left hmask]
    simp only [hx,hy,true_and,one_mul,character,F,
      ← mul_sum,← sum_mul,orth,Fintype.card_fin,eq,two_mul,pow_add]
    split_ifs <;> first | ring1 | tauto
  · simp only [h,↓reduceIte,sum_const_zero]
    unfold admissible at h
    split_ifs <;> first | ring1 | tauto

theorem pivot_bound (w : Col K l) :
    (∑ p, A.contribution w p) ≤
      (constant n m g l : ℤ) * Fintype.card K ^ (2*(n+m)-g) := by
  refine le_trans ?_ ((A.family w).total_bound (A.fx w) (A.fy w) (A.fy_add w) A.P A.px A.py)
  exact sum_le_sum fun p _ => (A.eliminate w p).le.trans (le_abs_self _)

/-- For l lower pivots, m free lower rows and g upper constraints,
b₀ = n + m + l and ρ = g + l. The exponent below is b₀ - ρ. -/
theorem count :
    Nat.card {z // A.good z} ≤ constant n m g l * Fintype.card K ^ (n+m-g) := by
  have h := sum_le_sum (s := univ) fun w _ => A.pivot_bound w
  rw [← A.expansion,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at h
  have hg := A.independent.rank_matrix (M := A.Y)
  have hle := A.Y.rank_le_card_width
  rw [hg,Fintype.card_fin,Fintype.card_fin] at hle
  have he : 2*(n+m)-g + l = n+m-g + (n+m+l) := by omega
  have hh : Nat.card {z // A.good z} * Fintype.card K^(n+m+l) ≤
      Fintype.card K^l * (constant n m g l * Fintype.card K^(2*(n+m)-g)) := by
    exact_mod_cast h
  rw [mul_left_comm,← pow_add,add_comm l,he,pow_add _ (n+m-g),← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

end TwistCompatibility.Elliptic.Boundary.EqNine.System
