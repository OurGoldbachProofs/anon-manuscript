import TutteFlowBoundaryPotentialSystems.TfbThreeTrees
import TutteFlowBoundaryPotentialSystems.TfbModularLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Every balanced cyclic demand is the boundary of a signing. -/
def SignConnected (G : Network V E) (k : ℕ) : Prop :=
  ∀ b : V → ZMod k, ∑ v, b v = 0 → ∃ f : E → ZMod k,
    (∀ e, f e = 1 ∨ f e = -1) ∧ boundary G f = b

theorem sign_group (G : Network V E) (k : ℕ) (hk : 3 ≤ k) (h : SignConnected G k) :
    GroupConnected G (ZMod k) := by
  have : Fact (1 < k) := ⟨by omega⟩
  intro b hb
  obtain ⟨f,sign,eq⟩ := h b hb
  refine ⟨f,fun e => ?_,eq⟩
  rcases sign e with he | he <;> simp [he]

/-- Before converting to signs, a zero-one boundary can be prescribed for
even moduli too. No division by two takes place in the cyclic group. -/
theorem tree_modular_bits
    (G : Network V E) (k : ℕ) (hk : 3 ≤ k) (h : TreePack G.src G.tgt k)
    (β : V → ZMod k) (bal : ∑ v, β v = 0) :
    ∃ g : E → ZMod k, (∀ e, g e = 0 ∨ g e = 1) ∧ boundary G g = β := by
  classical
  have : NeZero k := ⟨by omega⟩
  rcases isEmpty_or_nonempty V with empty | ne
  · exact ⟨0,fun _ => Or.inl rfl,funext fun v => empty.elim v⟩
  obtain ⟨r⟩ := ne
  obtain ⟨T,inj,nonsing⟩ := Rounding.tree_rows G r k h
  let u := fun v : {v // v ≠ r} => ((β v).val : ℤ)
  let b := fun v : {v // v ≠ r} => boundary G (Rounding.ones E) v - 2 * u v
  obtain ⟨f,z,hf,eq⟩ := modular_lift k hk _ T inj nonsing (Rounding.reduced_int G r) b
  let x := fun e => (1 - f e) / 2
  have hx (v : {v // v ≠ r}) : boundary G x v = ((u v - k * z v : ℤ) : ℝ) := by
    have net : boundary G f v = (b v : ℝ) + 2 * (k : ℝ) * (z v : ℝ) :=
      (Rounding.reduced_net G r f v).symm.trans (congrFun eq v)
    unfold x
    rw [Rounding.half_boundary,net]
    unfold b
    push_cast
    ring
  obtain ⟨y,hy,rest⟩ := Rounding.integer_root G r x (fun v => u v - k * z v) hx
  let δ : ℝ := 1 / ((Fintype.card E : ℝ) + 1)
  have nonneg : 0 ≤ δ := by unfold δ; positivity
  have small : (Fintype.card E : ℝ) * δ < 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith
  have bound (e) : -δ ≤ x e ∧ x e ≤ 1 + δ := by
    have he : |f e| ≤ 1 + δ := hf e
    obtain ⟨lo,hi⟩ := abs_le.mp he
    unfold x
    constructor <;> linarith
  obtain ⟨g,bit,bg⟩ := Rounding.exact_bits G y x δ nonneg small bound hy
  let cast := (Int.castRingHom (ZMod k)).toAddMonoidHom
  refine ⟨fun e => cast (g e),fun e => ?_,?_⟩
  · rcases bit e with he | he <;> simp [cast,he]
  apply Rounding.root_eq _ _ r (boundary_total _ _) bal
  intro v hv
  rw [boundary_map,bg,show y v = u ⟨v,hv⟩ - k * z ⟨v,hv⟩ from rest ⟨v,hv⟩]
  simp [u,cast]


/-- At any modulus the local obstruction is membership of the difference
from the reference boundary in twice the cyclic group. Any imbalance in
the chosen halves is two-torsion and can be absorbed at one vertex. -/
theorem tree_sign_iff (G : Network V E) (k : ℕ) (hk : 3 ≤ k) (h : TreePack G.src G.tgt k)
    (b : V → ZMod k) (hb : ∑ v, b v = 0) :
    (∃ f : E → ZMod k, (∀ e, f e = 1 ∨ f e = -1) ∧ boundary G f = b) ↔
      ∀ v, ∃ t : ZMod k, t + t = boundary G (fun _ => (1 : ZMod k)) v - b v := by
  classical
  let ones : E → ZMod k := fun _ => 1
  let a := boundary G ones
  constructor
  · rintro ⟨f,hf,eq⟩ v
    let g := fun e => if f e = 1 then (0 : ZMod k) else 1
    have rel : f + (g+g) = ones := by
      funext e
      by_cases he : f e = 1
      · simp [g,ones,he]
      · simp only [g,ones,Pi.add_apply,he,↓reduceIte]
        rw [(hf e).resolve_left he]
        abel
    have bd := congrArg (boundary G) rel
    rw [boundary_add,boundary_add,eq] at bd
    refine ⟨boundary G g v, ?_⟩
    change _ = boundary G ones v - b v
    rw [← bd,Pi.add_apply,Pi.add_apply]
    abel
  intro halves
  rcases isEmpty_or_nonempty V with empty | ne
  · exact ⟨0, fun e => empty.elim (G.src e), funext fun v => empty.elim v⟩
  obtain ⟨r⟩ := ne
  choose t ht using halves
  let s := ∑ v, t v
  have kernel : s + s = 0 := by
    unfold s
    simp only [← Finset.sum_add_distrib,ht,Finset.sum_sub_distrib,hb,boundary_total,sub_zero]
  let β := fun v => t v - point r s v
  have bal : ∑ v, β v = 0 := by simp [β, point, Finset.sum_sub_distrib, s]
  have double (v) : β v + β v = a v - b v := by
    have z : point r s v + point r s v = 0 := by unfold point; split <;> simp [kernel]
    calc
      _ = t v + t v - (point r s v + point r s v) := by unfold β; abel
      _ = a v - b v := by rw [z,sub_zero]; exact ht v
  obtain ⟨g,bit,bg⟩ := tree_modular_bits G k hk h β bal
  let f := fun e => ones e - (g e + g e)
  refine ⟨f,fun e => ?_,?_⟩
  · rcases bit e with he | he
    · exact Or.inl (by simp [f,he,ones])
    exact Or.inr (by unfold f ones; rw [he]; abel)
  have rel : f + (g + g) = ones := by funext e; simp [f]
  have eq := congrArg (boundary G) rel
  rw [boundary_add, boundary_add, bg] at eq
  refine add_right_cancel (show boundary G f + (β + β) = b + (β + β) from ?_)
  rw [eq]
  funext v
  change a v = b v + (β v + β v)
  rw [double]
  abel

/-- Multiplication by two is invertible at every odd modulus. -/
theorem tree_sign (G : Network V E) (k : ℕ) (hk : 3 ≤ k) (odd : Odd k)
    (h : TreePack G.src G.tgt k) : SignConnected G k := by
  intro b hb
  apply (tree_sign_iff G k hk h b hb).mpr
  intro v
  obtain ⟨t,ht⟩ := odd
  let h : ZMod k := (t : ZMod k) + 1
  have double : h + h = 1 := by
    have zero : (k : ZMod k) = (2 : ZMod k) * (t : ZMod k) + 1 := by
      simpa using congrArg (fun i : ℕ => (i : ZMod k)) ht
    rw [ZMod.natCast_self] at zero
    unfold h
    linear_combination -zero
  refine ⟨h * (boundary G (fun _ => (1 : ZMod k)) v - b v), ?_⟩
  rw [← add_mul,double,one_mul]

end Tfb
