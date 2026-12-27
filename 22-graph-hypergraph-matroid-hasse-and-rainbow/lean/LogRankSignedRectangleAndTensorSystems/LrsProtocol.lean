import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

-- Both participants learn the bit at the leaf.
set_option genCtorIdx false in
inductive ProtocolTree (X Y : Type) where
  | leaf (v : Bool)
  | row (q : X → Bool) (yes no : ProtocolTree X Y)
  | col (q : Y → Bool) (yes no : ProtocolTree X Y)

noncomputable def depth : ProtocolTree X Y → ℕ :=
  ProtocolTree.rec (motive := fun _ => ℕ) (fun _ => 0)
    (fun _ _ _ s t => max s t + 1) (fun _ _ _ s t => max s t + 1)

noncomputable def output : ProtocolTree X Y → X → Y → Bool :=
  ProtocolTree.rec (motive := fun _ => X → Y → Bool) (fun v _ _ => v)
    (fun q _ _ s t x y => if q x then s x y else t x y)
    (fun q _ _ s t x y => if q y then s x y else t x y)

def digit (v : Bool) : ℝ := if v then 1 else 0

def Computes (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y)
    (p : ProtocolTree X Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, digit (output p x y) = M x y

def Can (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) (c : ℕ) : Prop :=
  ∃ p, depth p ≤ c ∧ Computes M A B p

noncomputable def D [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℕ :=
  sInf {c | Can M Finset.univ Finset.univ c}

variable {M : Matrix X Y ℝ} {A A' : Finset X} {B B' : Finset Y} {c d : ℕ}

theorem Can.mono (h : Can M A B c) (ha : A' ⊆ A) (hb : B' ⊆ B) (hc : c ≤ d) :
    Can M A' B' d := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp.trans hc,fun x hx y hy => e x (ha hx) y (hb hy)⟩

theorem Can.constant (v : Bool) (h : ∀ x ∈ A, ∀ y ∈ B, M x y = digit v) : Can M A B c :=
  ⟨.leaf v, Nat.zero_le _, fun x hx y hy => (h x hx y hy).symm⟩

theorem Can.empty (h : A = ∅ ∨ B = ∅) : Can M A B c := by
  apply Can.constant false
  rcases h with rfl|rfl <;> simp

theorem Can.splitRows [DecidableEq X] (a : Finset X)
    (h : Can M a B c) (k : Can M (A \ a) B c) : Can M A B (c+1) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  refine ⟨.row (fun x => decide (x ∈ a)) p q, Nat.succ_le_succ (max_le hp hq), ?_⟩
  intro x hx y hy
  by_cases h' : x ∈ a
  · simpa only [output, decide_eq_true h', ite_true] using e x h' y hy
  · simpa only [output, decide_eq_false h', Bool.false_eq_true, ite_false] using
      f x (Finset.mem_sdiff.mpr ⟨hx,h'⟩) y hy

theorem Can.splitCols [DecidableEq Y] (b : Finset Y)
    (h : Can M A b c) (k : Can M A (B \ b) c) : Can M A B (c+1) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  refine ⟨.col (fun y => decide (y ∈ b)) p q, Nat.succ_le_succ (max_le hp hq), ?_⟩
  intro x hx y hy
  by_cases h' : y ∈ b
  · simpa only [output, decide_eq_true h', ite_true] using e x hx y h'
  · simpa only [output, decide_eq_false h', Bool.false_eq_true, ite_false] using
      f x hx y (Finset.mem_sdiff.mpr ⟨hy,h'⟩)

theorem D_le [Fintype X] [Fintype Y] (h : Can M Finset.univ Finset.univ c) : D M ≤ c :=
  Nat.sInf_le (s := {k | Can M Finset.univ Finset.univ k}) h

end LogRankSignedRectangleAndTensorSystems

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y X' Y' : Type}

noncomputable def pullTree (f : X' → X) (g : Y' → Y) : ProtocolTree X Y → ProtocolTree X' Y' :=
  ProtocolTree.rec (motive := fun _ => ProtocolTree X' Y') ProtocolTree.leaf
    (fun q _ _ s t => .row (q ∘ f) s t) (fun q _ _ s t => .col (q ∘ g) s t)

theorem pull_cost (f : X' → X) (g : Y' → Y) (p : ProtocolTree X Y) :
    depth (pullTree f g p) = depth p := by
  induction p <;> simp_all [pullTree, depth]

theorem pull_output (f : X' → X) (g : Y' → Y) (p : ProtocolTree X Y) (x : X') (y : Y') :
    output (pullTree f g p) x y = output p (f x) (g y) := by
  induction p <;> simp_all [pullTree, output]

theorem Can.pull {M : Matrix X Y ℝ} {N : Matrix X' Y' ℝ}
    {A : Finset X} {B : Finset Y} {A' : Finset X'} {B' : Finset Y'} {c : ℕ}
    (h : Can M A B c) (f : X' → X) (g : Y' → Y) (ha : ∀ i ∈ A', f i ∈ A)
    (hb : ∀ j ∈ B', g j ∈ B) (he : ∀ i ∈ A', ∀ j ∈ B', N i j = M (f i) (g j)) :
    Can N A' B' c := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨pullTree f g p, (pull_cost f g p).trans_le hp, ?_⟩
  intro x hx y hy
  rw [pull_output, e _ (ha x hx) _ (hb y hy), he x hx y hy]

end LogRankSignedRectangleAndTensorSystems
