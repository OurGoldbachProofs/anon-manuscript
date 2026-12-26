import CondensedFrontier.Sequence

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier.Scale
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {T : LightProfinite.{0}}

structure Weight where
  val : ℕ → ℕ
  tail : ∀ n, ∃ N, ∀ i ≥ N, n ≤ val i

instance weightOrder : Preorder Weight where
  le a b := ∀ i, b.val i ≤ a.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := (k i).trans (h i)

def common (a b : Weight) : Weight where
  val i := min (a.val i) (b.val i)
  tail n := by
    obtain ⟨N,h⟩ := a.tail n
    obtain ⟨M,k⟩ := b.tail n
    exact ⟨max N M,fun i hi => le_min (h i (by omega)) (k i (by omega))⟩

instance weightFiltered : IsFiltered Weight where
  nonempty := ⟨⟨id,fun n => ⟨n,fun _ => id⟩⟩⟩
  cocone_objs a b := ⟨common a b,homOfLE (fun _ => min_le_left _ _),
    homOfLE (fun _ => min_le_right _ _),trivial⟩
  cocone_maps _ _ _ _ := ⟨_,𝟙 _,Subsingleton.elim _ _⟩

lemma diagonal_choice (P : ℕ → ℕ → Prop) (hz : ∀ i, P i 0)
    (h : ∀ n, ∃ N, ∀ i ≥ N, P i n) : ∃ a : Weight, ∀ i, P i (a.val i) := by
  classical
  let f := fun i => Nat.findGreatest (P i) i
  have ht (n : ℕ) : ∃ N, ∀ i ≥ N, n ≤ f i := by
    obtain ⟨N,hn⟩ := h n
    exact ⟨max N n,fun i hi => Nat.le_findGreatest (by omega) (hn i (by omega))⟩
  exact ⟨⟨f,ht⟩,fun i => Nat.findGreatest_spec (Nat.zero_le i) (hz i)⟩
def box (a b : Weight) : Weight where
  val n := a.val (Nat.unpair n).1 + b.val (Nat.unpair n).2
  tail r := by
    obtain ⟨N,h⟩ := a.tail r
    obtain ⟨M,k⟩ := b.tail r
    refine ⟨Nat.pair N M,fun n hn => ?_⟩
    obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
    rw [Nat.unpair_pair]
    by_cases hi : N ≤ i
    · exact (h i hi).trans (Nat.le_add_right ..)
    have hj : M ≤ j := by
      by_contra! hj
      exact hn.not_gt ((Nat.pair_lt_pair_left j (by omega : i < N)).trans
        (Nat.pair_lt_pair_right N hj))
    exact (k j hj).trans (Nat.le_add_left ..)

lemma box_val (a b : Weight) (i j : ℕ) : (box a b).val (Nat.pair i j) = a.val i + b.val j := by
  simp [box]

lemma square_cofinal (w : Weight) : ∃ a : Weight, w ≤ box a a := by
  obtain ⟨a,ha⟩ := diagonal_choice (fun i r => ∀ k ≥ i, r+r ≤ w.val k)
    (fun _ _ _ => Nat.zero_le _) (by
      intro n
      obtain ⟨N,h⟩ := w.tail (n+n)
      exact ⟨N,fun _ hi _ hk => h _ (hi.trans hk)⟩)
  refine ⟨a,fun n => ?_⟩
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  rw [box_val]
  have := ha i _ (Nat.left_le_pair i j)
  have := ha j _ (Nat.right_le_pair i j)
  omega

lemma box_mono {a b c d : Weight} (h : a ≤ c) (k : b ≤ d) : box a b ≤ box c d :=
  fun _ => Nat.add_le_add (h _) (k _)

end CondensedFrontier.Scale
