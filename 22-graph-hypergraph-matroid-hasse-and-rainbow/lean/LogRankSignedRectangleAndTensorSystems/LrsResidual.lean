import LogRankSignedRectangleAndTensorSystems.LrsProtocol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {A a a' : Finset X} {B b b' : Finset Y}
  {c p q : ℕ}

-- Outside a surviving rectangle each already excluded strip can be solved.
-- This formulation allows binary search over a fixed sequence of removals.
def Outside (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y)
    (a : Finset X) (b : Finset Y) (c : ℕ) : Prop :=
  ∀ R ⊆ A, ∀ S ⊆ B, Disjoint R a ∨ Disjoint S b → Can M R S c

theorem Outside.join (h : Outside M A B a b c) (g : Outside M a b a' b' c) :
    Outside M A B a' b' (c+2) := by
  classical
  intro R hR S hS hdis
  apply Can.splitRows (R ∩ a)
  · apply Can.splitCols (S ∩ b)
    · apply g _ Finset.inter_subset_right _ Finset.inter_subset_right
      exact hdis.imp (fun e => e.mono_left Finset.inter_subset_left)
        (fun e => e.mono_left Finset.inter_subset_left)
    · apply h _ (Finset.inter_subset_left.trans hR) _ (Finset.sdiff_subset.trans hS)
      right
      apply Finset.disjoint_left.mpr
      intro y hy hyb
      obtain ⟨ys,ysb⟩ := Finset.mem_sdiff.mp hy
      exact ysb (Finset.mem_inter.mpr ⟨ys,hyb⟩)
  · have hd : Disjoint (R \ (R ∩ a)) a := by
      apply Finset.disjoint_left.mpr
      intro x hx hxa
      obtain ⟨xr,xra⟩ := Finset.mem_sdiff.mp hx
      exact xra (Finset.mem_inter.mpr ⟨xr,hxa⟩)
    exact (h _ (Finset.sdiff_subset.trans hR) _ hS (.inl hd)).mono
      (Finset.Subset.refl _) (Finset.Subset.refl _) (Nat.le_succ _)

def Shrinks (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) (p q c : ℕ) : Prop :=
  ∃ a ⊆ A, ∃ b ⊆ B, p * (a.card * b.card) ≤ q * (A.card * B.card) ∧ Outside M A B a b c

theorem Shrinks.twice (h : Shrinks M A B p q c)
    (g : ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b p q c) :
    Shrinks M A B (p*p) (q*q) (c+2) := by
  obtain ⟨a,ha,b,hb,u,e⟩ := h
  obtain ⟨a',ha',b',hb',v,f⟩ := g a ha b hb
  refine ⟨a', ha'.trans ha, b', hb'.trans hb, ?_, e.join f⟩
  calc
    _ = p * (p * (a'.card * b'.card)) := mul_assoc _ _ _
    _ ≤ p * (q * (a.card * b.card)) := Nat.mul_le_mul_left _ v
    _ = q * (p * (a.card * b.card)) := mul_left_comm _ _ _
    _ ≤ q * (q * (A.card * B.card)) := Nat.mul_le_mul_left _ u
    _ = _ := (mul_assoc _ _ _).symm

theorem Shrinks.relax {r s : ℕ} (h : Shrinks M A B p q c)
    (hp : 0 < p) (he : r*q ≤ s*p) : Shrinks M A B r s c := by
  obtain ⟨a,ha,b,hb,u,e⟩ := h
  refine ⟨a,ha,b,hb,?_,e⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = r * (p * (a.card*b.card)) := mul_left_comm _ _ _
    _ ≤ r * (q * (A.card*B.card)) := Nat.mul_le_mul_left _ u
    _ = r*q * (A.card*B.card) := (mul_assoc _ _ _).symm
    _ ≤ s*p * (A.card*B.card) := Nat.mul_le_mul_right _ he
    _ = _ := by ac_rfl

end LogRankSignedRectangleAndTensorSystems
