import TwistCompatibility.Elliptic.Padic.Ramified
import TwistCompatibility.Elliptic.Padic.Node
import TwistCompatibility.Elliptic.Collision

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

open Normalized Restoration
open Boundary (Pair)

def columns (a b : Class) : Local := (![a.1,b.1],![a.2,b.2])

def closeColumns (a b : Class) : Local :=
  (shear (columns a b).1,shear (columns a b).2)

def starRule (e β γ δ z : 𝔽) (even : Bool) : Rule e :=
  if even then Kind.rule e (.evenStar β γ δ) z
  else Kind.rule e (.oddStar β γ) (z+β)

def nodeMask (e γ z : 𝔽) (even : Bool) : Rule e :=
  Kind.rule e (.node γ even) (z + Kind.flip e (.node γ even))

def pattern (E H K D a b : Class) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = H+K ∧ b = E+H) ∨
  (a = H ∧ b = H+D) ∨ (a = K ∧ b = E+D)

variable {h k : ℚ_[p]} {a b c : Class}

theorem torsion_pattern (s : Distinct h k) :
    Torsion h k a b ↔ pattern (cl (-1 : ℚ_[p])) (cl h) (cl k) (cl (h-k)) a b := by
  rw [Torsion,root_product s,cl_mul s.left s.right,cl_neg s.left,
    show k-h = -(h-k) by ring,cl_neg (sub_ne_zero.mpr s.apart)]
  rfl

theorem even_chart (e β γ δ z : 𝔽) (a b : Class) :
    pattern (0,e) (1,β+z) (1,γ+z) (1,δ+z) a b ↔
      (starRule e β γ δ z true).test (columns a b) = 0 := by
  change _ ↔ (columns a b).2 - (starMatrix e β γ δ + z • LinearMap.id : Pair →ₗ[𝔽] Pair) (columns a b).1 = 0
  rw [sub_eq_zero,even_star_matrix]
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  have h : ∀ x : 𝔽, x = 0 ∨ x = 1 := by decide +kernel
  rcases h u with rfl|rfl <;> rcases h v with rfl|rfl <;>
    simp [pattern,Prod.ext_iff,columns,funext_iff,Fin.forall_fin_two,
      starMatrix,CharTwo.add_self_eq_zero] <;> grind

theorem odd_chart (e β γ δ z : 𝔽) (a b : Class) (hd : δ = e+γ) :
    pattern (0,e) (0,β+z) (1,γ+z) (1,δ+z) a b ↔
      (starRule e β γ δ z false).test (columns a b) = 0 := by
  change _ ↔ (columns a b).2 - (Upstream.Graph.A (β+γ) e (z+β)).mulVec (columns a b).1 = 0
  rw [sub_eq_zero,odd_star_matrix,hd]
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  have h : ∀ x : 𝔽, x = 0 ∨ x = 1 := by decide +kernel
  rcases h u with rfl|rfl <;> rcases h v with rfl|rfl <;>
    simp [pattern,Prod.ext_iff,columns,funext_iff,Fin.forall_fin_two,
      CharTwo.add_self_eq_zero] <;> grind

theorem node_chart (e γ z d : 𝔽) (a b : Class) :
    Allowed d (γ+e+z) a b ↔
      (nodeMask e γ z (decide (d = 0))).test (closeColumns a b) = 0 := by
  rw [nodeMask,closeColumns,node_test]
  change _ ↔ nodeRule e γ z (decide (d = 0)) ![a.1,b.1] ![a.2,b.2]
  have : ∀ (t d : 𝔽) (a b : Class), Allowed d t a b ↔
      if decide (d = 0) = true ∧ t ≠ 0 then ![a.1,b.1] = (0 : Pair)
      else a.1 = b.1 ∧ a.2 + b.2 = (if decide (d = 0) then 0 else t) * a.1 := by
    unfold Allowed
    decide +kernel
  exact this _ _ _ _

theorem odd_bit {v : 𝔽} (h : v ≠ 0) : v = 1 := by revert v; decide +kernel

theorem unit_repr {x : ℚ_[p]} (hx : ‖x‖ = 1) : cl x = (0,(cl x).2) :=
  Prod.ext (parity_zero hx) rfl

theorem twist_cluster (s : Cluster h k) {d : ℚ_[p]} (hd : d ≠ 0) :
    Cluster (d*h) (d*k) := by
  refine ⟨⟨mul_ne_zero hd s.left,mul_ne_zero hd s.right,
    fun e => s.apart (mul_left_cancel₀ hd e)⟩,?_,?_⟩
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left s.size (norm_nonneg _)
  rw [← mul_sub,norm_mul,norm_mul,s.diff]

theorem ramified_mask (hp : p ≠ 2) (s : Cluster h k) (hk : ‖k‖ = 1)
    {d : ℚ_[p]} (hd : d.valuation = 1) :
    (a,b,c) ∈ Set.range (kummerMap (d*h) (d*k)) ↔
    a+b+c = 0 ∧
      (starRule (bit (-1 : ZMod p)) (cl h).2 (cl k).2 (cl (h-k)).2 (cl d).2
        (decide ((cl h).1 = 0))).test (columns a b) = 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have he : (cl d).1 = 1 := by simp [cl,hd]
  have hs := twist_cluster s hd0
  have hv : (cl (d*k)).1 = 1 := by rw [cl_mul hd0 s.right,Prod.fst_add,he,parity_zero hk,add_zero]
  rw [range_iff hp hs.toDistinct,torsion_image hp hs hv,torsion_pattern hs.toDistinct,mn,
    ← mul_sub,cl_mul hd0 s.left,cl_mul hd0 s.right,cl_mul hd0 (sub_ne_zero.mpr s.apart)]
  have hu : cl d + cl k = (1,(cl k).2+(cl d).2) :=
    Prod.ext (by rw [Prod.fst_add,he,parity_zero hk,add_zero]) (add_comm _ _)
  have hw : cl d + cl (h-k) = (1,(cl (h-k)).2+(cl d).2) :=
    Prod.ext (by rw [Prod.fst_add,he,parity_zero (s.diff.trans hk),add_zero]) (add_comm _ _)
  rw [hu,hw]
  apply and_congr_right
  intro _
  by_cases ht : (cl h).1 = 0
  · have ha : cl d + cl h = (1,(cl h).2+(cl d).2) :=
      Prod.ext (by rw [Prod.fst_add,he,ht,add_zero]) (add_comm _ _)
    rw [ha,decide_eq_true ht,even_chart]
  have ha : cl d + cl h = (0,(cl h).2+(cl d).2) :=
    Prod.ext (by rw [Prod.fst_add,he,odd_bit ht,CharTwo.add_self_eq_zero]) (add_comm _ _)
  have hn := s.size.lt_of_ne (fun e => ht (parity_zero (e.trans hk)))
  rw [ha,decide_eq_false ht]
  apply odd_chart
  rw [small_left hp hn,cl_neg s.right,mn,Prod.snd_add]

theorem multiplicative_mask (hp : p ≠ 2) (s : Node h k) {d : ℚ_[p]} (hd : ‖d‖ = 1) :
    (a,b,c) ∈ Set.range (kummerMap (d*h) (d*k)) ↔
    a+b+c = 0 ∧ (nodeMask (bit (-1 : ZMod p)) (cl k).2 (cl d).2
      (decide ((cl h).1 = 0))).test (closeColumns a b) = 0 := by
  have hd0 := nonzero_norm hd
  have hs : Node (d*h) (d*k) := ⟨mul_ne_zero hd0 s.left,by
    rw [norm_mul,hd,one_mul]; exact s.small, by rw [norm_mul,hd,s.right,one_mul]⟩
  have he : cl (-(d*k)) = (0,(cl k).2 + bit (-1 : ZMod p) + (cl d).2) := by
    rw [cl_neg hs.distinct.right,mn,cl_mul hd0 s.distinct.right]
    apply Prod.ext
    · rw [Prod.fst_add,Prod.fst_add,parity_zero hd,parity_zero s.right,zero_add,zero_add]
    simp only [Prod.snd_add]
    abel
  rw [range_iff hp hs.distinct,node_image hp hs he,cl_mul hd0 s.left,Prod.fst_add,
    parity_zero hd,zero_add,node_chart]

end TwistCompatibility.Elliptic.Odd
