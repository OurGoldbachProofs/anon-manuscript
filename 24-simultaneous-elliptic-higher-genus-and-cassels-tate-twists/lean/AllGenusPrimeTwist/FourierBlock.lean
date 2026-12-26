import AllGenusPrimeTwist.FourierTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
open Matrix Finset
open scoped Classical
noncomputable section
namespace AllGenusPrimeTwist.Frequency
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
  {n m : ℕ}

abbrev Col (K : Type) (n : ℕ) := Fin n → K
abbrev Freq (K : Type) (n m : ℕ) := Col K n × Col K m
abbrev Args (K : Type) (n m : ℕ) := Col K n × Col K n × Col K m × Col K m

structure Model (K : Type) [Field K] (n m : ℕ) extends Pencil K n m where
  F : Col K n → Col K n
  G₂ : Col K n →+ Col K n
  H : Col K n → Col K m
  J : Col K n →+ Col K m

namespace Model
variable (A : Model K n m)

def front (x y : Col K n) (u v : Col K m) : Col K n := fun i =>
  x i * ((A.G *ᵥ y) i + (A.Bᵀ *ᵥ v) i) + y i * ((A.G *ᵥ x) i + (A.Bᵀ *ᵥ u) i) +
  x i * y i + A.F x i + A.G₂ y i +
  (A.α i * (A.Bᵀ *ᵥ u) i)^2 + (A.β i * (A.Bᵀ *ᵥ v) i)^2

def back (x y : Col K n) (u v : Col K m) : Col K m := fun j =>
  u j * (A.B *ᵥ y) j + v j * (A.B *ᵥ x) j + A.H x j + A.J y j

def valid (x y : Col K n) := (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
  ∀ j, (A.B *ᵥ x) j ≠ 0 ∨ (A.B *ᵥ y) j ≠ 0

def good (z : Args K n m) := A.valid z.1 z.2.1 ∧
  A.front z.1 z.2.1 z.2.2.1 z.2.2.2 = 0 ∧ A.back z.1 z.2.1 z.2.2.1 z.2.2.2 = 0

def term (p : Freq K n m) (z : Args K n m) : ℤ :=
  if A.valid z.1 z.2.1 then χ (p.1 ⬝ᵥ A.front z.1 z.2.1 z.2.2.1 z.2.2.2 +
    p.2 ⬝ᵥ A.back z.1 z.2.1 z.2.2.1 z.2.2.2) else 0

def contrib (p : Freq K n m) := ∑ z, A.term p z

lemma expansion :
    (Nat.card {z // A.good z} : ℤ) * (Fintype.card K : ℤ)^(n+m) = ∑ p, A.contrib p := by
  unfold contrib
  rw [sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h : A.valid z.1 z.2.1
  · simp only [term, good, h, true_and, ↓reduceIte, χ_add, ← mul_sum, ← sum_mul, orth,
      Fintype.card_fin, pow_add]
    split_ifs <;> first | ring1 | tauto
  · simp [term, good, h]

def rhs (c s : Col K n) := A.B *ᵥ (fun i => c i * s i)

section
variable {K : Type} [Field K] [CharP K 2] (A : Model K n m)
lemma sqterm (c s t : Col K n) (u : Col K m) (hs : ∀ i, s i ^ 2 = t i) :
    (∑ i, t i * (c i * (A.Bᵀ *ᵥ u) i)^2) = (u ⬝ᵥ A.rhs c s)^2 := by
  rw [rhs, ← dotProduct_transpose_mulVec]
  unfold dotProduct
  rw [sum_pow_char]
  refine sum_congr rfl fun i _ => ?_
  rw [← hs i]
  ring

def fx (p : Freq K n m) (x : Col K n) := p.1 ⬝ᵥ A.F x + p.2 ⬝ᵥ A.H x
def gy (p : Freq K n m) (y : Col K n) := p.1 ⬝ᵥ A.G₂ y + p.2 ⬝ᵥ A.J y

lemma phase_eq (p : Freq K n m) (x y s : Col K n) (u v : Col K m)
    (hs : ∀ i, s i ^ 2 = p.1 i) :
    p.1 ⬝ᵥ A.front x y u v + p.2 ⬝ᵥ A.back x y u v =
      y ⬝ᵥ (A.M p.1 *ᵥ x) + A.fx p x + A.gy p y +
      u ⬝ᵥ (A.D p.1 p.2 *ᵥ y) + v ⬝ᵥ (A.D p.1 p.2 *ᵥ x) +
      (u ⬝ᵥ A.rhs A.α s)^2 + (v ⬝ᵥ A.rhs A.β s)^2 := by
  rw [← A.sqterm _ _ _ u hs, ← A.sqterm _ _ _ v hs]
  have cross (z : Col K m) (w : Col K n) :
      z ⬝ᵥ ((A.B * diagonal p.1) *ᵥ w) = ∑ i, p.1 i * (w i * (A.Bᵀ *ᵥ z) i) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec]
    unfold dotProduct
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]; ring
  simp only [Pencil.M, Pencil.D, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
    cross, fx, gy]
  simp only [← mulVec_mulVec]
  simp only [dotProduct, front, back, mulVec_diagonal, mul_add, sum_add_distrib]
  simp only [mul_left_comm, mul_comm, mul_assoc]
  abel

end
def extend0 (v : Col K m) : Option (Fin m) → K := fun j => j.elim 0 v

section
variable {K : Type} [Field K] (A : Model K n m)
lemma ceq (p : Freq K n m) (x : Col K n) (a : Col K m) :
    A.C p.1 p.2 *ᵥ x = extend0 a ↔ (∑ i, x i) = 0 ∧ A.D p.1 p.2 *ᵥ x = a := by
  rw [funext_iff, Option.forall, funext_iff (f := A.D p.1 p.2 *ᵥ x)]
  simp [Pencil.C, extend0, mulVec, dotProduct]

end
lemma eliminate (p : Freq K n m) (s : Col K n) (hs : ∀ i, s i ^ 2 = p.1 i) :
    A.contrib p = (Fintype.card K : ℤ)^(2*m) *
      gated (A.M p.1) (A.C p.1 p.2) (extend0 (A.rhs A.β s)) (extend0 (A.rhs A.α s))
        (A.fx p) (A.gy p) (mask A.B univ) := by
  unfold contrib gated
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let z := y ⬝ᵥ (A.M p.1 *ᵥ x) + A.fx p x + A.gy p y
  have e (u v : Col K m) : A.term p (x,y,u,v) =
      if A.valid x y then χ z * χ (u ⬝ᵥ (A.D p.1 p.2 *ᵥ y + A.rhs A.α s)) *
        χ (v ⬝ᵥ (A.D p.1 p.2 *ᵥ x + A.rhs A.β s)) else 0 := by
    simp only [term, A.phase_eq p x y s u v hs, z, dotProduct_add, χ_add, χ_sq]
    split <;> ring
  have eq (w a : Col K m) : w+a = 0 ↔ w = a := by
    rw [add_eq_zero_iff_eq_neg, show -a = a by ext; exact CharTwo.neg_eq _]
  simp only [e, A.ceq]
  by_cases h : A.valid x y
  · simp only [ite_eq_left h]
    obtain ⟨hx,hy,hn⟩ := h
    simp only [hx, hy, hn, mask, mem_univ, forall_const, true_and,
      ← mul_sum, ← sum_mul, orth, eq, Fintype.card_fin, two_mul, pow_add, z]
    split_ifs <;> first | ring1 | tauto
  · simp only [h, ↓reduceIte, sum_const_zero, mask, mem_univ, forall_const]
    unfold valid at h
    split_ifs <;> first | ring1 | tauto

section
variable {K : Type} [Field K] (A : Model K n m)
lemma cpos (p : Freq K n m) (hn : 0 < n) : 0 < (A.C p.1 p.2).rank := by
  let C := A.C p.1 p.2
  let x : Col K n := Pi.single (⟨0,hn⟩ : Fin n) (1 : K)
  have h : C.mulVecLin x ≠ 0 := by
    intro e
    have hh := congrFun e none
    simp [x, C, Pencil.C, mulVec, dotProduct_single] at hh
  have : Nontrivial (LinearMap.range C.mulVecLin) :=
    ⟨⟨⟨_, x, rfl⟩, 0, fun e => h (congrArg Subtype.val e)⟩⟩
  exact Module.finrank_pos

variable [Fintype K]
def cost (d r : Fin (n+1)) (p : Freq K n m) : ℤ :=
  if d.val+r.val+1 ≤ n ∧ A.inStratum d r p then
    2^m * (Fintype.card K : ℤ)^(2*m + 2*(n-1-d.val)-r.val) else 0

lemma cost_nonneg (d r : Fin (n+1)) (p : Freq K n m) : 0 ≤ A.cost d r p := by
  unfold cost; split <;> positivity

lemma total : (budget A.toPencil : ℤ) = ∑ p, ∑ d, ∑ r, A.cost d r p := by
  rw [sum_comm (f := fun p d => ∑ r, A.cost d r p)]
  unfold budget
  push_cast
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases e : d.val+r.val+1 ≤ n
  · simp only [cost, e, true_and, ↓reduceIte, Pencil.count, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← sum_boole, sum_mul]
    simp
  · simp [cost, e]

end

lemma point (hn : 0 < n) (p : Freq K n m) : A.contrib p ≤ ∑ d, ∑ r, A.cost d r p := by
  obtain ⟨s, hs⟩ := roots p.1
  let C := A.C p.1 p.2
  let M := A.M p.1
  let a := extend0 (A.rhs A.β s)
  let b := extend0 (A.rhs A.α s)
  rw [A.eliminate p s hs]
  by_cases he : ∃ x y, C *ᵥ x = a ∧ C *ᵥ y = b ∧
      ∀ j, (A.B *ᵥ x) j ≠ 0 ∨ (A.B *ᵥ y) j ≠ 0
  · obtain ⟨x,y,hx,hy,hxy⟩ := he
    obtain ⟨sx,dx⟩ := (A.ceq p x _).mp hx
    obtain ⟨sy,dy⟩ := (A.ceq p y _).mp hy
    let R := (fromBlocks M Cᵀ C 0).rank
    have hc : 0 < C.rank := A.cpos p hn
    have hc' : C.rank ≤ n := by simpa using C.rank_le_card_width
    have hr : 2*C.rank ≤ R ∧ R ≤ n+C.rank := by simpa [R] using ranks M C
    let d : Fin (n+1) := ⟨C.rank-1, by omega⟩
    let r : Fin (n+1) := ⟨R-2*C.rank, by omega⟩
    have hd : C.rank = d.val+1 := by dsimp [d]; omega
    have hr' : R = 2*(d.val+1)+r.val := by dsimp [r]; omega
    have ok : d.val+r.val+1 ≤ n ∧ A.inStratum d r p :=
      ⟨by omega, hd, hr', s,y,x,hs,sy,sx,dy,dx,fun j => (hxy j).symm⟩
    refine le_trans (b := A.cost d r p) ?_ (le_trans
      (single_le_sum (f := fun i => A.cost d i p) (fun i _ => A.cost_nonneg d i p) (mem_univ r))
      (single_le_sum (f := fun i => ∑ j, A.cost i j p)
        (fun i _ => sum_nonneg fun j _ => A.cost_nonneg i j p) (mem_univ d)))
    have hb := mask_bound M C a b A.B univ (A.fx p) (A.gy p) (by
      intro u v; simp [gy, dotProduct_add]; abel)
    rw [card_univ, Fintype.card_fin] at hb
    have hv := border_value M C
    rw [Fintype.card_fin, show 2*(n + Fintype.card (Option (Fin m))) - R =
        2*Fintype.card (Option (Fin m)) + (2*(n-1-d.val)-r.val) by omega, pow_add] at hv
    have hg := mul_left_cancel₀ (by positivity :
      (Fintype.card K : ℤ)^(2*Fintype.card (Option (Fin m))) ≠ 0) hv
    rw [hg] at hb
    rw [cost, ite_eq_left ok, show 2*m+2*(n-1-d.val)-r.val =
      2*m+(2*(n-1-d.val)-r.val) by omega, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (by positivity)
  · have hz : gated M C a b (A.fx p) (A.gy p) (mask A.B univ) = 0 := by
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
      split
      · rename_i h
        have h' : ¬∀ j, (A.B *ᵥ x) j ≠ 0 ∨ (A.B *ᵥ y) j ≠ 0 :=
          fun e => he ⟨x,y,h.1,h.2,e⟩
        simp [mask, h']
      · rfl
    rw [hz, mul_zero]
    exact sum_nonneg fun d _ => sum_nonneg fun r _ => A.cost_nonneg d r p

lemma estimate (hn : 0 < n) :
    Nat.card {z // A.good z} * Fintype.card K ^ (n+m) ≤ budget A.toPencil := by
  have h := sum_le_sum (s := univ) fun p _ => A.point hn p
  rw [← A.total, ← A.expansion] at h
  exact_mod_cast h

end Model
end AllGenusPrimeTwist.Frequency
