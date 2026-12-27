import AllGenusCasselsTate.Extension
import AllGenusCasselsTate.Spanning

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Joint
open Central Finset
variable {n : ℕ} {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module F V]
variable {B : Input n →ₗ[F] Input n →ₗ[F] V} {π : G → Input n} {γ : G → V}

/-- The primitive collects all upper triangular entries, with no independence assumption. -/
structure Packet (B : Input n →ₗ[F] Input n →ₗ[F] V) (π : G → Input n) (γ : G → V) : Prop where
  projection : ∀ a b, π (a*b) = π a + π b
  onto : Function.Surjective π
  primitive : ∀ a b, γ (a*b) = γ a + γ b + B (π a) (π b)
  characters : ∀ h : G → F, (∀ a b, h (a*b) = h a + h b) →
    ∀ a b, π a = π b → h a = h b

def directions (B : Input n →ₗ[F] Input n →ₗ[F] V) :=
  Submodule.span F (Set.range fun x => B x x)

theorem scalar (d : Packet B π γ) (l : Module.Dual F V) :
    Data (B.compr₂ l) π (fun a => l (γ a)) := by
  refine ⟨d.projection,d.onto,?_,d.characters⟩
  intro a b
  rw [d.primitive,map_add,map_add]
  rfl

theorem upper_bound (d : Packet B π γ) (a b : G) (h : π a = π b) :
    γ a - γ b ∈ directions B := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have alt : Alt (B.compr₂ l) := by
    intro x
    exact ((directions B).mem_dualAnnihilator l).mp hl _ (Submodule.subset_span ⟨x,rfl⟩)
  rw [map_sub,sub_eq_zero]
  exact constant (scalar d l) alt a b h

lemma twice (v : V) : v + v = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun x : F => x • v) (CharTwo.add_self_eq_zero (1:F))

theorem shift (d : Packet B π γ) (v : V) (hv : v ∈ directions B) :
    ∃ c, ∀ a, π (a*c) = π a ∧ γ (a*c) = γ a + v := by
  unfold directions at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := d.onto y
    refine ⟨b*b,fun a => ?_⟩
    rw [d.projection,d.projection,d.primitive,d.primitive,d.projection,twice,twice]
    simp
  | zero => exact ⟨1,fun a => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨b*c,fun a => by rw [← mul_assoc,(hc _).1,(hc _).2,(hb _).1,(hb _).2,add_assoc]; simp⟩
  | smul t x _ hx =>
    rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) t with rfl|rfl
    · exact ⟨1,fun a => by simp⟩
    · simpa using hx

theorem affine_iff (d : Packet B π γ) (a : G) (v : V) :
    (∃ b, π b = π a ∧ γ b = v) ↔ v - γ a ∈ directions B := by
  constructor
  · rintro ⟨b,h,rfl⟩
    exact upper_bound d b a h
  intro h
  obtain ⟨c,hc⟩ := shift d _ h
  exact ⟨a*c,(hc a).1,by rw [(hc a).2];abel⟩

variable [Fintype G] [DecidableEq V]

def slice (π : G → Input n) (γ : G → V) (u : Input n) (v : V) :=
  univ.filter fun a => π a = u ∧ γ a = v

theorem equal_sizes (d : Packet B π γ) (u : Input n) (x y : V)
    (h : y - x ∈ directions B) : (slice π γ u x).card = (slice π γ u y).card := by
  obtain ⟨c,hc⟩ := shift d _ h
  refine card_bij' (fun a _ => a*c) (fun a _ => a*c⁻¹) ?_ ?_
    (fun a _ => mul_inv_cancel_right _ _) (fun a _ => inv_mul_cancel_right _ _)
  · intro a ha
    simp only [slice,mem_filter,mem_univ,true_and] at *
    rw [(hc _).1,(hc _).2,ha.1,ha.2]
    exact ⟨rfl,by abel⟩
  intro a ha
  have w := hc (a*c⁻¹)
  rw [inv_mul_cancel_right] at w
  simp only [slice,mem_filter,mem_univ,true_and] at ha ⊢
  refine ⟨w.1.symm.trans ha.1,?_⟩
  exact add_right_cancel (b := y-x) (w.2.symm.trans (ha.2.trans (by abel)))

/-- Exact relative mass of a prescribed tuple of entries. -/
theorem mass [Fintype V] (d : Packet B π γ) (a : G) :
    (slice π γ (π a) (γ a)).card * 2 ^ Module.finrank F (directions B) =
      (univ.filter fun b => π b = π a).card := by
  classical
  let W := directions B
  let cells : W → Finset G := fun v => slice π γ (π a) (γ a + v.val)
  have union : univ.biUnion cells = (univ.filter fun b => π b = π a) := by
    ext b
    constructor
    · intro h
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
      simp only [cells,slice,mem_filter,mem_univ,true_and] at hv ⊢
      exact hv.1
    intro h
    have e := (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨⟨γ b - γ a,upper_bound d b a e⟩,mem_univ _,?_⟩
    simp only [cells,slice,mem_filter,mem_univ,true_and]
    exact ⟨e,by abel⟩
  have disj : (↑(univ : Finset W) : Set W).PairwiseDisjoint cells := by
    intro v _ w _ ne
    apply disjoint_left.mpr
    intro b hv hw
    simp only [cells,slice,mem_filter,mem_univ,true_and] at hv hw
    exact ne (Subtype.ext (add_left_cancel (hv.2.symm.trans hw.2)))
  have size (v : W) : (cells v).card = (slice π γ (π a) (γ a)).card := by
    symm
    apply equal_sizes d
    simpa only [add_sub_cancel_left] using (show γ a + v.val - γ a ∈ W by
      rw [add_sub_cancel_left]
      exact v.property)
  rw [← union,card_biUnion disj]
  simp_rw [size]
  rw [sum_const,card_univ,smul_eq_mul,Module.card_eq_pow_finrank (K := F)]
  rw [show Fintype.card F = 2 from ZMod.card 2, Nat.mul_comm]

end Joint
end AllGenusCasselsTate
